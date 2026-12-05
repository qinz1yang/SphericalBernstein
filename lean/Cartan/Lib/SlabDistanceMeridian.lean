import Cartan.Lib.SlabDistanceRays
import Cartan.Lib.FoldedLevelRayCalculus

noncomputable section

open Set Filter Topology Real
open scoped ContDiff InnerProductSpace

namespace Cartan.SlabDistanceMeridian

open SlabDistanceRays FoldedSlabRayCoordinates FoldedLevelRayMotions AngularCylinder

variable {param : ℝ} {sectionMap : Field (Vec 4)} (chart : Chart param sectionMap)

private def extract (vec : Vec 6) : Vec 3 := !₂[vec 0,vec 1,vec 5]

private theorem extract_smooth : ContDiff ℝ ∞ extract := by
  apply contDiff_euclidean.mpr
  intro idx
  fin_cases idx
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 6)).contDiff
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 6)).contDiff
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (5 : Fin 6)).contDiff

private theorem extract_insert (vec : Vec 3) : extract (insert vec) = vec := by
  ext idx; fin_cases idx <;> rfl

private theorem near_site {time label : ℝ} (radial : Band time) (inside : label ∈ Interior) :
    ∀ᶠ site : ℝ × ℝ in 𝓝 (time,label), Band site.1 ∧ site.2 ∈ SharpContinuation.labels := by
  have near := ((isOpen_Ioo.preimage Real.continuous_exp).prod (isOpen_Ioo (a := -(π/6)) (b := π/6))).mem_nhds
    (show (time,label) ∈ (exp ⁻¹' Ioo (1/4 : ℝ) 13) ×ˢ Interior from ⟨radial,inside⟩)
  exact eventually_of_mem near fun _ hs => ⟨hs.1,Ioo_subset_Icc_self hs.2⟩

include chart in
theorem center_smooth {time label : ℝ} (radial : Band time) (inside : label ∈ Interior) :
    ContDiffAt ℝ ∞ (Function.uncurry (Folded.sectionSlice sectionMap)) (time,label) := by
  let src := fun site : ℝ × ℝ => ((site.1,matrixDirection site.2 1),(0:ℝ))
  have zero : Allowed 0 := by norm_num [Allowed]
  have hs : ContDiff ℝ ∞ src := (contDiff_fst.prodMk (direction_smooth.comp contDiff_snd)).prodMk contDiff_const
  have hf := chart.smooth_forward.contDiffAt (domain_open.mem_nhds (source_one (label := label) radial zero))
  have regular := extract_smooth.contDiffAt.comp _ ((hf.comp (time,label) hs.contDiffAt).snd)
  apply regular.congr_of_eventuallyEq
  filter_upwards [near_site radial inside] with site hsite
  change Folded.sectionSlice sectionMap site.1 site.2 = extract (chart.forward ((site.1,matrixDirection site.2 1),0)).2
  rw [forward_one chart hsite.1 hsite.2 zero]
  simp [parallelSlice,extract_insert]

include chart in
theorem moving_label_nonzero {time label angle : ℝ} (radial : Band time) (inside : label ∈ Interior)
    (bound : Allowed angle) {velocity : Vec 3}
    (rate : HasDerivAt (fun arg => position sectionMap time arg angle) velocity label) : velocity ≠ 0 := by
  let curve := fun arg => (FoldedCoreSlab.timeAt param time,insert (position sectionMap time arg angle))
  let readLabel := fun point : Point 6 => (chart.read point).1.2 (1 : Fin 5)
  have valid := Ioo_subset_Icc_self inside
  have member := image_one chart radial valid bound
  have obs : DifferentiableAt ℝ readLabel (curve label) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 5)).differentiableAt.comp _
    (((read_smooth chart member).differentiableAt (by simp)).fst.snd)
  have law : (fun arg => readLabel (curve arg)) =ᶠ[𝓝 label] sin := by
    filter_upwards [isOpen_Ioo.mem_nhds inside] with arg harg
    change (chart.read (_,insert (position sectionMap time arg angle))).1.2 1 = sin arg
    rw [read_one chart radial (Ioo_subset_Icc_self harg) bound,direction_identity]; rfl
  intro vanish
  subst velocity
  have pathRate : HasDerivAt curve (0,insert 0) label := (hasDerivAt_const _ _).prodMk
    (insert.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ rate)
  have tested := (obs.hasFDerivAt.comp_hasDerivAt label pathRate).unique ((hasDerivAt_sin label).congr_of_eventuallyEq law)
  have positive : 0 < cos label := cos_pos_of_mem_Ioo ⟨by linarith [inside.1,pi_pos],by linarith [inside.2,pi_pos]⟩
  exact positive.ne' (by simpa only [map_zero,show ((0:ℝ),(0 : Vec 6)) = (0 : Point 6) from rfl] using tested.symm)

include chart in
theorem center_frame {time label : ℝ} (radial : Band time) (inside : label ∈ Interior) :
    FoldedContactGram.Frame (Folded.sectionSlice sectionMap) param time label := by
  let points := Folded.sectionSlice sectionMap
  have zero : Allowed 0 := by norm_num [Allowed]
  have reg := center_smooth chart radial inside
  have unit : ∀ᶠ site : ℝ × ℝ in 𝓝 (time,label), ‖points site.1 site.2‖ = 1 := by
    filter_upwards [near_site radial inside] with site hs
    simpa [points,position,parallelSlice] using position_unit chart hs.1 hs.2 zero
  have diff : DifferentiableAt ℝ (points time) label :=
    (reg.differentiableAt (by simp)).comp (f := fun arg : ℝ => (time,arg)) label (by fun_prop)
  have rate : HasDerivAt (fun arg => position sectionMap time arg 0) (derivAxis 1 points time label) label := by
    simpa [position,parallelSlice,derivAxis,points] using diff.hasDerivAt
  exact FoldedContactRegularFrame.of_regular param (reg.of_le (by simp)) unit
    (moving_label_nonzero chart radial inside zero rate)

theorem norm_of_tests {points : Field (Vec 3)} {time label angle : ℝ} {vec : Vec 3}
    (frame : FoldedContactGram.Frame points param time label)
    (radial : ⟪parallelSlice points time label angle,vec⟫_ℝ = 0)
    (normal : ⟪FoldedContactGram.ray points time label angle,vec⟫_ℝ = 1)
    (along : ⟪FoldedContactGram.tangent points time label,vec⟫_ℝ = 0) : ‖vec‖ = 1 := by
  simp only [parallelSlice,FoldedContactGram.ray,inner_add_left,real_inner_smul_left] at radial normal
  have first : ⟪points time label,vec⟫_ℝ = -sin angle := by
    linear_combination cos angle * radial - sin angle * normal - ⟪points time label,vec⟫_ℝ * Real.cos_sq_add_sin_sq angle
  have second : ⟪sliceNormal points time label,vec⟫_ℝ = cos angle := by
    linear_combination sin angle * radial + cos angle * normal - ⟪sliceNormal points time label,vec⟫_ℝ * Real.cos_sq_add_sin_sq angle
  have expansion := FoldedContactFrameCalculus.frame_expand _ _ _ vec frame.pointUnit frame.normalUnit frame.tangentUnit
    frame.pointNormal frame.pointTangent frame.normalTangent
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq]
  conv_lhs => lhs; rw [expansion]
  simp only [inner_add_left,real_inner_smul_left,first,second,along,mul_zero,add_zero,one_pow]
  nlinarith only [sin_sq_add_cos_sq angle]

end Cartan.SlabDistanceMeridian
