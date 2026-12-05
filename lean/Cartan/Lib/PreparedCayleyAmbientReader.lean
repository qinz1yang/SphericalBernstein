import Cartan.Lib.PreparedCayleyMatrixCone
import Cartan.Lib.PreparedCayleyRegularity
import Cartan.Lib.CayleyFiniteCylinderJets
import Cartan.Lib.FoldedSignedCayleyGramGerm

noncomputable section

open Set Function Filter Topology Real
open scoped ContDiff InnerProductSpace Matrix.Norms.Frobenius

namespace Cartan.PreparedCayleyAmbientReader

open AngularCylinder Folded FoldedCenterPreparation FoldedSixJetRowChart FoldedSixJetInverseChart
open BindingCayleyColumns FoldedPrescribedCayleyChart FoldedLevelRayCalculus
open PreparedCayleyMatrixCone CayleyFiniteCylinderJets

set_option maxHeartbeats 1400000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] Folded.roundSection Folded.fittedRows

abbrev ChartSpace := Parameter × Coords 6

def source (coord : Coords 6) : Input :=
  (coord 0,FoldedSlabRayCoordinates.matrixDirection (coord 1) (rotationAt coord),coord 2)

private theorem source_regular (time label amp : ℝ) : ContDiffAt ℝ 5 source (center time label amp) := by
  let loc := center time label amp
  let ray := fun coord : Coords 6 => (!₂[cos (coord 1),sin (coord 1),0] : Vec 3)
  have rs : ContDiffAt ℝ 5 ray loc := by apply (contDiffAt_piLp 2).mpr; intro index; fin_cases index <;> simp [ray] <;> fun_prop
  have smooth := PreparedCayleyRegularity.rotateRay_regular (coord := id) (base := loc) contDiffAt_id rs (atCenter := rfl)
  have front : ContDiff ℝ 5 CoreSlabOrbitCoordinates.front := by
    apply (contDiff_piLp 2).mpr
    intro index
    change ContDiff ℝ 5 (fun vec : Vec 6 => vec index.castSucc)
    fun_prop
  have angular : ContDiffAt ℝ 5 (fun coord => (source coord).2.1) loc := by
    convert front.contDiffAt.comp loc smooth using 1
    funext coord; ext index; fin_cases index <;> rfl
  exact (by fun_prop : ContDiffAt ℝ 5 (fun coord : Coords 6 => coord 0) loc).prodMk (angular.prodMk (by fun_prop))

def lift (pts : Field (Vec 3)) (param : ℝ) (coord : Coords 6) : Point 6 := (clock param (coord 0),tubeChart pts coord)

private theorem lift_eq (pts : Field (Vec 3)) (param : ℝ) : lift pts param = FoldedPrescribedChartReadout.signedChart pts param 1 false false := by
  funext coord
  simp only [lift,FoldedPrescribedChartReadout.signedChart,CoreSlabOrbitCoordinates.sign,Bool.false_eq_true,ite_false,one_mul,one_smul]
  have identity (vec : Vec 5) : FoldedBindingMatrix.action 1 vec = vec := by
    apply (FoldedBindingMatrix.action 1).injective
    simpa only [one_mul] using (CoreSlabOrbitCoordinates.action_product 1 1 vec)
  refine Prod.ext rfl ?_
  change _ = CoreSlabOrbitCoordinates.append (FoldedBindingMatrix.action 1 (CoreSlabOrbitCoordinates.front _)) _
  rw [identity,CoreSlabOrbitCoordinates.append_front]

private theorem angular_unit {data : MovingData} {param : ℝ} (tube : BufferedTube data param) {rows : BandRows}
    (buffer : SectionBuffer (roundSection data rows)) {coord : Coords 6} (valid : coord 1 ∈ Ioo (0 : ℝ) (π/6)) :
    ‖tubeChart (sectionSlice (roundSection data rows)) coord‖ = 1 := by
  let pts := sectionSlice (roundSection data rows)
  let pt := pts (coord 0) (coord 1)
  let normal := sliceNormal pts (coord 0) (coord 1)
  have hp : ‖pt‖ = 1 := FoldedInteriorAngularChart.slice_unit data tube rows buffer _ _ valid
  have hn : ‖normal‖ = 1 := by
    simpa only [FoldedTubeDualCoordinate.heightVelocity,sin_zero,neg_zero,zero_smul,cos_zero,one_smul,zero_add] using
      (FoldedVolumeAngularFrame.angular_frame buffer (coord 0) (height := 0) valid (by norm_num)).2.2.1
  have orth : ⟪pt,normal⟫_ℝ = 0 := by
    change ⟪pt,direction (crossVec pt _)⟫_ℝ = 0
    rw [direction,real_inner_smul_right,real_inner_comm,EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
    simp [crossVec,dot_self_cross]
  change ‖BindingLevelRayDifferential.meridianEmbedding (rotationAt coord) (parallelSlice pts (coord 0) (coord 1) (coord 2))‖ = 1
  rw [LinearIsometry.norm_map]
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  change ‖cos (coord 2) • pt + sin (coord 2) • normal‖ ^ 2 = 1 ^ 2
  rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,orth,mul_zero,mul_zero,norm_smul,norm_smul,hp,hn,
    mul_one,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
  nlinarith only [sin_sq_add_cos_sq (coord 2)]

private def back (param value : ℝ) := log (√param * sinh value)

private theorem back_clock {param : ℝ} (hp : 0 < param) (time : ℝ) : back param (clock param time) = time := by
  simp only [back,clock,stripTime,ite_eq_right hp.ne',sinh_arsinh]
  rw [mul_comm (√param),div_mul_cancel₀ _ (sqrt_pos.mpr hp).ne',log_exp]

theorem readouts {data : MovingData} {param : ℝ} (hp : 0 < param) (tube : BufferedTube data param)
    (time label amp : ℝ) (small : |amp| < 1/2^18) :
    let site := center time label amp
    ∃ (model : ChartSpace → Point 6) (height : Parameter × Point 6 → ℝ),
      ContDiffAt ℝ 3 model (0,site) ∧ ContDiffAt ℝ 3 height (0,model (0,site)) ∧
      ∀ᶠ arg : ChartSpace in 𝓝 (0,site), SectionBuffer (sectionAt data param arg.1) →
        arg.2 1 ∈ Ioo (0 : ℝ) (π/6) →
        let pts := points data param arg.1
        let actual := lift pts param
        let metric := tubeMetric pts param
        (metric arg.2).PosDef → model arg = actual arg.2 ∧ Readout actual (fiber height arg.1) metric arg.2 := by
  intro site
  let origin : ChartSpace := (0,site)
  let base := source site
  have nz : base.2.1 ≠ 0 := norm_ne_zero_iff.mp ((FoldedSlabSpectralDistance.unit_direction _ _).trans_ne one_ne_zero)
  obtain ⟨spatial,read,ss,hs,agree⟩ := local_height tube (base := base) nz small
  let route := fun arg : ChartSpace => (arg.1,source arg.2)
  have routeS : ContDiffAt ℝ 5 route origin := contDiffAt_fst.prodMk ((source_regular time label amp).comp origin contDiffAt_snd)
  let model := fun arg : ChartSpace => (clock param (arg.2 0),spatial (route arg))
  have ms : ContDiffAt ℝ 3 model origin := by
    apply ContDiffAt.prodMk
    · unfold clock stripTime; simp only [ite_eq_right hp.ne']; fun_prop
    · exact (ss.of_le (by decide)).comp (f := route) origin (routeS.of_le (by decide))
  let height := fun arg : Parameter × Point 6 => read (arg.1,back param arg.2.1,arg.2.2)
  have bs : ContDiffAt ℝ 3 (back param) (clock param time) := by
    have hn : √param * sinh (clock param time) ≠ 0 := (mul_pos (sqrt_pos.mpr hp) (sinh_pos_iff.mpr (clock_pos hp time))).ne'
    unfold back
    fun_prop (disch := exact hn)
  have heightS : ContDiffAt ℝ 3 height (0,model origin) := by
    have returned : back param (model origin).1 = time := back_clock hp time
    have hsr : ContDiffAt ℝ 3 read (0,back param (model origin).1,(model origin).2) := by rw [returned]; exact hs.of_le (by decide)
    have ts : ContDiffAt ℝ 3 (fun arg : Parameter × Point 6 => arg.2.1) (0,model origin) := by fun_prop
    have vs : ContDiffAt ℝ 3 (fun arg : Parameter × Point 6 => arg.2.2) (0,model origin) := by fun_prop
    have timeReg : ContDiffAt ℝ 3 (fun arg : Parameter × Point 6 => back param arg.2.1) (0,model origin) :=
      ContDiffAt.comp (g := back param) (f := fun arg : Parameter × Point 6 => arg.2.1) (0,model origin) bs ts
    exact hsr.comp (f := fun arg : Parameter × Point 6 => (arg.1,back param arg.2.1,arg.2.2)) (0,model origin)
      (contDiffAt_fst.prodMk (timeReg.prodMk vs))
  have consistency : ∀ᶠ arg : ChartSpace in 𝓝 origin, SectionBuffer (sectionAt data param arg.1) →
      model arg = lift (points data param arg.1) param arg.2 ∧ height (arg.1,model arg) = arg.2 2 := by
    filter_upwards [routeS.continuousAt.tendsto agree] with arg near allowed
    have ray := near.2 allowed (arg.2 1) (rotationAt arg.2) 1 zero_lt_one (one_smul _ _).symm
    rw [one_smul] at ray
    refine ⟨Prod.ext rfl ray,?_⟩
    dsimp only [height,model]; rw [back_clock hp]; exact near.1
  refine ⟨model,height,ms,heightS,?_⟩
  have sample : ContinuousAt (fun arg : ChartSpace => (arg.1,model arg)) origin := continuousAt_fst.prodMk ms.continuousAt
  filter_upwards [ms.eventually (by decide),consistency.eventually_nhds,sample.tendsto (heightS.eventually (by decide))] with arg modelReg consistent heightReg buffer valid
  intro pts actual metric rank
  have inc : ContDiffAt ℝ 3 (fun coord : Coords 6 => (arg.1,coord)) arg.2 := contDiffAt_const.prodMk contDiffAt_id
  have eqn : ∀ᶠ coord in 𝓝 arg.2, model (arg.1,coord) = actual coord ∧ height (arg.1,model (arg.1,coord)) = coord 2 := by
    filter_upwards [inc.continuousAt.tendsto consistent] with coord near using near buffer
  have smooth : ContDiffAt ℝ 3 actual arg.2 := (modelReg.comp (f := fun coord => (arg.1,coord)) arg.2 inc).congr_of_eventuallyEq (eqn.mono fun _ h => h.1.symm)
  have gram : metric =ᶠ[𝓝 arg.2] CylinderCoordinateGramJets.gramField actual := by
    filter_upwards [smooth.eventually (by decide)] with coord reg
    have spatialReg : ContDiffAt ℝ 3 (tubeChart pts) coord := reg.snd
    exact (FoldedSignedCayleyGramGerm.gram_at hp spatialReg 1 false).trans (congrArg (fun chart => CylinderCoordinateGramJets.gramField chart coord) (lift_eq pts param).symm)
  have ee := eqn.self_of_nhds.1
  refine ⟨ee,⟨smooth,?_,?_,?_,gram,isUnit_iff_ne_zero.mpr rank.det_pos.ne'⟩⟩
  · filter_upwards [(continuous_apply (1 : Fin 6)).continuousAt.eventually_mem (isOpen_Ioo.mem_nhds valid)] with coord hz
    exact angular_unit tube buffer hz
  · change ContDiffAt ℝ 3 height (arg.1,model arg) at heightReg
    rw [← ee]; exact heightReg.comp (f := fun point => (arg.1,point)) _ (contDiffAt_const.prodMk contDiffAt_id)
  · filter_upwards [eqn] with coord h
    change height (arg.1,actual coord) = coord 2
    rw [← h.1]; exact h.2

end Cartan.PreparedCayleyAmbientReader
