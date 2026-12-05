import Cartan.Lib.PreparedCayleyCubicRay
import Cartan.Lib.FoldedSlabOrbitRecovery
import Cartan.Lib.TimeFiberSmoothInverse

noncomputable section

open Set Real Filter Topology Function
open scoped ContDiff Matrix.Norms.Frobenius InnerProductSpace

namespace Cartan.PreparedCayleyMatrixCone

open Folded FoldedCenterPreparation FoldedSixJetRowChart FoldedCubicMeridianFrame
open FoldedSixJetInverseChart FoldedCubicMatrixRay FoldedSlabSpectralDistance
open FoldedMatrixCovariants hiding Rotation
open FoldedSlabOrbitRecovery (Fiber)
open FoldedSlabRayCoordinates (matrixDirection)
open FoldedBindingDisk (Rotation)

abbrev Input := ℝ × Fiber
abbrev JointInput := Parameter × Input

def RaysAt (data : MovingData) (param : ℝ) (spatial : JointInput → Vec 6) (arg : JointInput) : Prop :=
  ∀ label (rotation : Rotation) (scale : ℝ), 0 < scale → arg.2.2.1 = scale • matrixDirection label rotation →
    spatial arg = scale • FoldedSlabSpectralDistance.place rotation
      (parallelSlice (points data param arg.1) arg.2.1 label arg.2.2.2)

set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
attribute [local irreducible] Folded.roundSection Folded.fittedRows

theorem spatial_model {data : MovingData} {param : ℝ} (tube : BufferedTube data param) {base : Input} (nz : base.2.1 ≠ 0) :
    ∃ spatial : JointInput → Vec 6, ContDiffAt ℝ 5 spatial (0,base) ∧
      ∀ᶠ arg in 𝓝 (0,base), SectionBuffer (sectionAt data param arg.1) → RaysAt data param spatial arg := by
  let site := (base.1,cubic (matrix base.2.1))
  obtain ⟨center,normal,cs,ns,agrees⟩ := PreparedCayleyCubicRay.coefficients_model tube
    (site := site) ⟨trivial,invariant_mem nz⟩
  let origin : JointInput := (0,base)
  let vec := fun arg : JointInput => arg.2.2.1
  let unit := fun arg : JointInput => matrix (vec arg)
  let angle := fun arg : JointInput => arg.2.2.2
  let project := fun arg : JointInput => (arg.1,arg.2.1,cubic (unit arg))
  have vs : ContDiffAt ℝ 5 vec origin := by unfold vec; fun_prop
  have us : ContDiffAt ℝ 5 unit origin := ((matrix_smooth nz).of_le (by simp)).comp (f := vec) origin vs
  have phaseS := (FoldedMatrixAmbientBlocks.smooth_cubic.of_le (by simp : (5 : WithTop ℕ∞) ≤ ∞)).contDiffAt.comp (f := unit) origin us
  have ps : ContDiffAt ℝ 5 project origin := contDiffAt_fst.prodMk ((contDiffAt_fst.comp origin contDiffAt_snd).prodMk phaseS)
  have as : ContDiffAt ℝ 5 angle origin := by unfold angle; fun_prop
  let coeff := fun arg => cos (angle arg) • center (project arg) + sin (angle arg) • normal (project arg)
  have cds : ContDiffAt ℝ 5 coeff origin := (as.cos.smul ((cs.of_le (by decide)).comp (f := project) origin ps)).add
    (as.sin.smul (ns.comp (f := project) origin ps))
  let spatial := fun arg : JointInput => ‖vec arg‖ • ambient (unit arg,coeff arg)
  refine ⟨spatial,(vs.norm ℝ nz).smul ((ambient_smooth.of_le (by simp)).contDiffAt.comp (f := fun arg => (unit arg,coeff arg)) origin (us.prodMk cds)),?_⟩
  filter_upwards [ps.continuousAt.tendsto agrees] with arg agree allowed label rotation scale positive vecEq
  have matEq : unit arg = spin rotation (diagonal (cos label) (sin label)) := by
    dsimp only [unit,vec]; rw [vecEq,scaled_matrix label rotation positive]
  have pEq : phase label = (project arg).2.2 := by simp only [project,matEq,cubic_spin,cubic_diagonal,phase]
  have cEq := agree allowed label pEq
  have scaled : ‖vec arg‖ = scale := by
    dsimp only [vec]; rw [vecEq,norm_smul,FoldedCubicMatrixRay.direction_norm,mul_one,Real.norm_of_nonneg positive.le]
  dsimp only [spatial]
  rw [scaled,matEq,ambient_at_ray]
  simp only [coeff,place_add,place_smul,cEq.1,cEq.2]
  rfl

private theorem fitted_unit {data : MovingData} {param : ℝ} (tube : BufferedTube data param) (time : ℝ)
    {label : ℝ} (valid : label ∈ FoldedSquareTube.labels) (amp : ℝ) (rotation : Rotation) :
    ‖FoldedSlabSpectralDistance.place rotation (parallelSlice (angularSlice data param) time label amp)‖ = 1 := by
  have chart := Proof.folded_square_reference_chart data param tube (FoldedRadialRowSection.fitted_descent tube)
  have frame := FoldedContactRegularFrame.of_regular param (FoldedFittedCenterHessian.fitted_smooth tube (time,label))
    (Eventually.of_forall (FoldedHessianMeridianCharts.fitted_unit data tube))
    (norm_pos_iff.mp (FoldedHessianMeridianCharts.fitted_length (site := (time,label)) chart valid))
  let pts := angularSlice data param
  have unit : ‖pts time label‖ = 1 := FoldedHessianMeridianCharts.fitted_unit data tube (time,label)
  have ns : ‖sliceNormal pts time label‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) (FoldedBarrierFittedRegularity.cross_ne tube chart time valid)
  have orth : ⟪pts time label,sliceNormal pts time label⟫_ℝ = 0 := frame.pointNormal
  have distEq := FoldedSlabSpectralDistance.same_frame rotation (parallelSlice pts time label amp) 0
  have zero : FoldedSlabSpectralDistance.place rotation 0 = 0 := map_zero (CoreSlabOrbitCoordinates.lift rotation false)
  rw [zero,dist_zero_right,dist_zero_right] at distEq
  rw [distEq]
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [parallelSlice,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,orth,mul_zero,mul_zero,
    norm_smul,norm_smul,unit,ns,mul_one,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
  nlinarith only [sin_sq_add_cos_sq amp]

theorem fitted_orbit_bound {data : MovingData} {param : ℝ} (tube : BufferedTube data param) (time : ℝ) :
    ∃ bound : ℝ, 0 ≤ bound ∧ ∀ first ∈ FoldedSquareTube.rectangle, ∀ second ∈ FoldedSquareTube.rectangle,
      ∀ left right : Rotation,
      let ray := FoldedSquareTube.strip (angularSlice data param) time
      let chord := dist (FoldedSlabSpectralDistance.place left (ray first)) (FoldedSlabSpectralDistance.place right (ray second))
      dist (matrixDirection first.1 left) (matrixDirection second.1 right) ≤ bound * chord ∧
      dist first.2 second.2 ≤ bound * chord := by
  let original := roundSection data (fittedRows data param)
  let ray := FoldedSquareTube.strip (angularSlice data param) time
  have chart := Proof.folded_square_reference_chart data param tube (FoldedRadialRowSection.fitted_descent tube)
  obtain ⟨lower,lp,chords⟩ := Proof.folded_square_parallel_chord data param tube chart
  obtain ⟨gap,gp,gaps⟩ := Proof.folded_square_parallel_gaps data param tube chart
  let square := FoldedSlice.targetLevel time
  have sqValid : square ∈ Ico (0 : ℝ) 1 := ⟨(FoldedSlice.targetLevel_mem time).1.le,(FoldedSlice.targetLevel_mem time).2⟩
  have eqRay : ray = FoldedSquareTube.strip (FoldedSquareTube.fittedPoints data param) square := by
    funext pair
    change parallelSlice (angularSlice data param) time pair.1 pair.2 = _
    rw [← FoldedFittedCenterHessian.fitted_slice,FoldedInteriorAngularChart.parallel_at_logSquare]
  have ordered (pair : ℝ × ℝ) (hp : pair ∈ FoldedSquareTube.rectangle) (index : Fin 3) : 0 ≤ sliceGap (ray pair) index := by
    rw [eqRay]
    exact (mul_nonneg gp.le (FoldedBufferSampleRecovery.source_gap_nonneg hp.1 index)).trans (gaps _ sqValid pair hp index)
  refine ⟨2 * gap⁻¹ + 2 * lower⁻¹,by positivity,?_⟩
  intro first hf second hs left right _ chord
  have canonical : dist (ray first) (ray second) ≤ chord := ordered_distance (ordered first hf) (ordered second hs) left right
  have pairBound : dist first second ≤ lower⁻¹ * chord := by
    rw [← div_eq_inv_mul]; exact (le_div_iff₀' lp).mpr ((chords _ sqValid first hf second hs).trans (eqRay ▸ canonical))
  have labelBound : dist first.1 second.1 ≤ dist first second := by rw [Prod.dist_eq]; exact le_max_left ..
  have heightBound : dist first.2 second.2 ≤ dist first second := by rw [Prod.dist_eq]; exact le_max_right ..
  have fixed := fixed_distance (target := ray first) hf.1 gp (eqRay.symm ▸ gaps _ sqValid first hf) left right
  have doubled : dist (FoldedSlabSpectralDistance.place left (ray first)) (FoldedSlabSpectralDistance.place right (ray first)) ≤ 2 * chord := by
    have tri := dist_triangle (FoldedSlabSpectralDistance.place left (ray first)) (FoldedSlabSpectralDistance.place right (ray second)) (FoldedSlabSpectralDistance.place right (ray first))
    rw [same_frame,dist_comm (ray second)] at tri; linarith only [tri,canonical]
  have orbitBound := fixed.trans (mul_le_mul_of_nonneg_left doubled (inv_nonneg.mpr gp.le))
  have triangle := dist_triangle (matrixDirection first.1 left) (matrixDirection first.1 right) (matrixDirection second.1 right)
  have sectionBound := direction_distance right first.1 second.1
  constructor
  · linarith only [triangle,orbitBound,sectionBound,labelBound,pairBound]
  · apply (heightBound.trans pairBound).trans (mul_le_mul_of_nonneg_right _ dist_nonneg)
    linarith [inv_pos.mpr lp,inv_pos.mpr gp]

theorem fiber_rank {data : MovingData} {param : ℝ} (tube : BufferedTube data param) {base : Input}
    (nz : base.2.1 ≠ 0) (small : |base.2.2| < 1/2^18) {spatial : JointInput → Vec 6}
    (smooth : ContDiffAt ℝ 5 spatial (0,base))
    (rays : ∀ᶠ arg in 𝓝 (0,base), SectionBuffer (sectionAt data param arg.1) → RaysAt data param spatial arg) :
    (fderiv ℝ (fun pair : Fiber => spatial (0,base.1,pair)) base.2).IsInvertible := by
  let model := fun pair : Fiber => spatial (0,base.1,pair)
  have inclusion : ContDiffAt ℝ 5 (fun pair : Fiber => ((0 : Parameter),base.1,pair)) base.2 := by fun_prop
  have reg : DifferentiableAt ℝ model base.2 := (smooth.comp (f := fun pair : Fiber => (0,base.1,pair)) base.2 inclusion).differentiableAt (by decide)
  have zeroBuffer : SectionBuffer (sectionAt data param 0) := by
    simpa only [sectionAt,rowsAt_zero] using FoldedCapRowCurvatureControl.fitted_section_buffer tube
  have narrow : ∀ᶠ pair : Fiber in 𝓝 base.2, |pair.2| < 1/2^18 := continuousAt_snd.abs.eventually_lt continuousAt_const small
  have presented : ∀ᶠ pair : Fiber in 𝓝 base.2, ∃ label ∈ FoldedSquareTube.labels, ∃ rotation : Rotation,
      (label,pair.2) ∈ FoldedSquareTube.rectangle ∧ pair.1 = ‖pair.1‖ • matrixDirection label rotation ∧
      model pair = ‖pair.1‖ • FoldedSlabSpectralDistance.place rotation (parallelSlice (angularSlice data param) base.1 label pair.2) := by
    filter_upwards [inclusion.continuousAt.tendsto rays,continuousAt_fst.eventually_ne nz,narrow] with pair eqn nonzero amp
    obtain ⟨label,valid,rotation,eq⟩ := presentation nonzero
    refine ⟨label,valid,rotation,⟨valid,abs_le.mp amp.le⟩,eq,?_⟩
    simpa only [points_zero] using eqn zeroBuffer label rotation _ (norm_pos_iff.mpr nonzero) eq
  obtain ⟨label,valid,left,anchorBound,anchorEq,leftEq⟩ := presented.self_of_nhds
  obtain ⟨bound,bp,control⟩ := fitted_orbit_bound tube base.1
  let large := max (2*bound+1) (bound*(2/‖base.2.1‖))
  have compare : ∀ᶠ pair in 𝓝 base.2, dist (id pair) (id base.2) ≤ large * dist (model pair) (model base.2) := by
    filter_upwards [presented,continuousAt_fst.eventually_ne nz] with pair someRep nonzero
    obtain ⟨other,otherValid,right,inRect,otherEq,rightEq⟩ := someRep
    obtain ⟨directions,offsets⟩ := control _ anchorBound _ inRect left right
    obtain ⟨matrices,angles⟩ := FoldedSlabScaledDistance.compare (norm_pos_iff.mpr nonzero) (norm_pos_iff.mpr nz) bp
      (unit_direction other right) (fitted_unit tube _ valid _ left) (fitted_unit tube _ otherValid _ right) directions
    change dist pair base.2 ≤ _
    rw [dist_comm pair base.2,dist_comm (model pair),leftEq,rightEq,Prod.dist_eq]
    apply max_le
    · exact ((congrArg₂ dist anchorEq otherEq).le.trans matrices).trans (mul_le_mul_of_nonneg_right (le_max_left ..) dist_nonneg)
    · exact (offsets.trans (mul_le_mul_of_nonneg_left angles bp)).trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right ..) dist_nonneg)
  let linear := fderiv ℝ model base.2
  have inj : Injective linear := by
    apply (injective_iff_map_eq_zero linear).mpr
    intro vel vanish
    have lower := SpherePointwiseChordRank.differential_bound differentiableAt_id reg compare vel
    change ‖fderiv ℝ id base.2 vel‖ ≤ large * ‖linear vel‖ at lower
    simpa only [fderiv_id,ContinuousLinearMap.id_apply,vanish,norm_zero,mul_zero,norm_le_zero_iff] using lower
  have dims : Module.finrank ℝ Fiber = Module.finrank ℝ (Vec 6) := by simp [FoldedSlabOrbitRecovery.Fiber,Vec,Module.finrank_prod]
  have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims (f := linear.toLinearMap)).mp inj
  exact ⟨(LinearEquiv.ofBijective linear.toLinearMap ⟨inj,onto⟩).toContinuousLinearEquiv,rfl⟩

theorem local_height {data : MovingData} {param : ℝ} (tube : BufferedTube data param) {base : Input}
    (nz : base.2.1 ≠ 0) (small : |base.2.2| < 1/2^18) :
    ∃ (spatial : JointInput → Vec 6) (height : Parameter × AngularCylinder.Point 6 → ℝ),
      ContDiffAt ℝ 5 spatial (0,base) ∧ ContDiffAt ℝ 5 height (0,base.1,spatial (0,base)) ∧
      ∀ᶠ arg in 𝓝 (0,base), height (arg.1,arg.2.1,spatial arg) = arg.2.2.2 ∧
        (SectionBuffer (sectionAt data param arg.1) → RaysAt data param spatial arg) := by
  obtain ⟨spatial,ss,rays⟩ := spatial_model tube nz
  have rank := fiber_rank tube nz small ss rays
  let site : Parameter × AngularCylinder.Point 6 := (0,base.1,spatial (0,base))
  let residual := fun arg : (Parameter × AngularCylinder.Point 6) × Fiber => spatial (arg.1.1,arg.1.2.1,arg.2) - arg.1.2.2
  have rs : ContDiffAt ℝ 5 residual (site,base.2) := (ss.comp (f := fun arg => (arg.1.1,arg.1.2.1,arg.2))
    (site,base.2) (by fun_prop)).sub (by fun_prop)
  let lin := fderiv ℝ residual (site,base.2) ∘L ContinuousLinearMap.inr ℝ (Parameter × AngularCylinder.Point 6) Fiber
  have hd : HasFDerivAt (fun pair => residual (site,pair)) lin base.2 := (rs.differentiableAt (by decide)).hasFDerivAt.comp base.2 (hasFDerivAt_prodMk_right site base.2)
  have grad : fderiv ℝ (fun pair : Fiber => residual (site,pair)) base.2 = fderiv ℝ (fun pair : Fiber => spatial (0,base.1,pair)) base.2 := fderiv_sub_const _
  have inv : lin.IsInvertible := hd.fderiv ▸ grad.symm ▸ rank
  have order : (5 : WithTop ℕ∞) ≠ 0 := by decide
  let read := rs.implicitFunction order inv
  have readSmooth : ContDiffAt ℝ 5 read site := rs.contDiffAt_implicitFunction order inv
  let route := fun arg : JointInput => ((arg.1,arg.2.1,spatial arg),arg.2.2)
  have rt : ContinuousAt route (0,base) := (continuousAt_fst.prodMk ((continuousAt_fst.comp continuousAt_snd).prodMk ss.continuousAt)).prodMk (continuousAt_snd.comp continuousAt_snd)
  refine ⟨spatial,fun arg => (read arg).2,ss,readSmooth.snd,?_⟩
  filter_upwards [rt.tendsto (rs.eventually_apply_eq_iff_implicitFunction order inv),rays] with arg eqn eqR
  have readEq : read (arg.1,arg.2.1,spatial arg) = arg.2.2 := eqn.mp (by simp only [residual,route,site,sub_self])
  exact ⟨congrArg Prod.snd readEq,eqR⟩

end Cartan.PreparedCayleyMatrixCone
