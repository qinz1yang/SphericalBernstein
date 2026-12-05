import Cartan.Lib.FoldedCenterRowProfileChart
import Cartan.Lib.FoldedFinePrescribedVolume
import Cartan.Lib.FoldedTubeHeightMeridian
import Cartan.Lib.FoldedFrozenTubeGradient
import Cartan.Lib.SlabCenterTubeColumns

noncomputable section

open Set Filter Function Topology
open scoped ContDiff InnerProductSpace

namespace Cartan.FoldedCenterRowSlopeChart

open Folded FoldedCenterPreparation FoldedSquareTube FoldedSixJetRowChart FoldedInvariantTubeJetMetric
open FoldedFrozenTubeSamples FoldedFrozenTubeLocalChart FoldedCenterRowProfileChart FoldedContactGram
open FoldedBarrierRawEuler (wall)
open FoldedBarrierFittedRegularity (chamber_mem)

set_option maxHeartbeats 1300000
set_option maxRecDepth 5000
attribute [local irreducible] Folded.roundSection Folded.fittedRows

theorem fitted_transverse {data : MovingData} {dim : ℕ}
    (tube : BufferedTube data (SharpContinuation.parameter dim))
    {pos : Triple} (label : pos 1 ∈ Icc (0:ℝ) wall) (small : |pos 2| ≤ 1 / 2^18)
    {localRay : Joint → Vec 3} (reg : ContDiffAt ℝ 1 localRay (0,pos))
    (eqn : (fun q => localRay (0,q)) =ᶠ[𝓝 pos] rayAt (Section data dim 0)) :
    ∀ first second : ℝ, first • velocity localRay (0,pos) 1 + second • velocity localRay (0,pos) 2 = 0 →
      first = 0 ∧ second = 0 := by
  let param := SharpContinuation.parameter dim
  let pts := angularSlice data param
  let time := pos 0
  let angle := pos 1
  let height := pos 2
  have same : (fun q => localRay (0,q)) =ᶠ[𝓝 pos] fun q => parallelSlice pts (q 0) (q 1) (q 2) := by
    rw [FoldedFrozenTubeGradient.section_zero] at eqn
    change (fun q => localRay (0,q)) =ᶠ[𝓝 pos] (fun q => parallelSlice (sectionSlice (fitted data param)) (q 0) (q 1) (q 2)) at eqn
    rw [FoldedFittedCenterHessian.fitted_slice] at eqn
    exact eqn
  have labelEq : deriv (fun z => parallelSlice pts time z height) angle = velocity localRay (0,pos) 1 := by
    simpa [Function.update] using (velocity_deriv (reg.differentiableAt (by decide)) same 1).deriv
  have heightEq : deriv (parallelSlice pts time angle) height = velocity localRay (0,pos) 2 := by
    simpa [Function.update] using (velocity_deriv (reg.differentiableAt (by decide)) same 2).deriv
  have buffer := FoldedCapRowCurvatureControl.fitted_section_buffer tube
  obtain ⟨lower,positive,stretch⟩ := FoldedInteriorAngularChart.stretch_at_time buffer
  have alongNe := norm_pos_iff.mp (positive.trans_le (stretch time angle height (chamber_mem label) small).1)
  rw [FoldedFittedCenterHessian.fitted_slice] at alongNe
  have chart := Proof.folded_square_reference_chart data param tube (FoldedRadialRowSection.fitted_descent tube)
  have frame : Frame pts param time angle := FoldedContactRegularFrame.of_regular param
    (FoldedFittedCenterHessian.fitted_smooth tube (time,angle))
    (Eventually.of_forall (FoldedHessianMeridianCharts.fitted_unit data tube))
    (norm_pos_iff.mp (FoldedHessianMeridianCharts.fitted_length (site := (time,angle)) chart (chamber_mem label)))
  let vertical := (-Real.sin height) • pts time angle + Real.cos height • sliceNormal pts time angle
  have he : deriv (parallelSlice pts time angle) height = vertical :=
    (((Real.hasDerivAt_cos _).smul_const _).add ((Real.hasDerivAt_sin _).smul_const _)).deriv
  have unit : ‖vertical‖ ^ 2 = 1 := by
    dsimp only [vertical]
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
      frame.pointNormal,norm_smul,norm_smul,frame.pointUnit,frame.normalUnit]
    simp [Real.norm_eq_abs,sq_abs]
  have leq : deriv (fun z => parallelSlice pts time z height) angle =
      Real.cos height • derivAxis 1 pts time angle + Real.sin height • derivAxis 1 (sliceNormal pts) time angle := by
    exact (((SlabCenterTubeColumns.label_line frame.positionDiff).const_smul (Real.cos height)).add
      ((SlabCenterTubeColumns.label_line frame.normalDiff).const_smul (Real.sin height))).deriv
  have perp : ⟪deriv (fun z => parallelSlice pts time z height) angle,vertical⟫_ℝ = 0 := by
    rw [leq,frame.angularPoint,frame.angularNormal]
    have left := (real_inner_comm (pts time angle) (tangent pts time angle)).trans frame.pointTangent
    have right := (real_inner_comm (sliceNormal pts time angle) (tangent pts time angle)).trans frame.normalTangent
    simp only [vertical,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      left,right,mul_zero,add_zero]
  rw [← labelEq,← heightEq,he]
  exact FoldedTubeHeightMeridian.independent_of_perp alongNe perp unit

theorem readings_chart {data : MovingData} {dim : ℕ} (hp : 0 < SharpContinuation.parameter dim)
    (tube : BufferedTube data (SharpContinuation.parameter dim))
    {pos : Triple} (label : pos 1 ∈ Icc (0:ℝ) wall) (small : |pos 2| ≤ 1 / 2^22) :
    ∃ value length : Joint → ℝ, ContinuousAt value (0,pos) ∧ ContinuousAt length (0,pos) ∧
      ∀ᶠ arg in 𝓝 (0,pos), SectionBuffer (Section data dim arg.1) → regular arg.2 → narrow arg.2 →
        value arg = valueAtPos dim (Section data dim arg.1) arg.2 ∧
        length arg = slopeAtPos dim (Section data dim arg.1) arg.2 := by
  let param := SharpContinuation.parameter dim
  let origin : Joint := (0,pos)
  obtain ⟨ray,value,rs,vs,agree⟩ := local_profile hp tube label
  have zb : SectionBuffer (Section data dim 0) := FoldedFrozenTubeGradient.section_zero data dim ▸ FoldedCapRowCurvatureControl.fitted_section_buffer tube
  have inc : ContinuousAt (fun q : Triple => ((0:Parameter),q)) pos := continuousAt_const.prodMk continuousAt_id
  have ze : (fun q => ray (0,q)) =ᶠ[𝓝 pos] rayAt (Section data dim 0) := by
    filter_upwards [inc.tendsto agree] with q eqn using (eqn zb).1
  let rate := fun arg : Joint => timeRate param (arg.2 0)
  let block := fun arg : Joint => gramBlock (rate arg) (velocity ray arg)
  have rn : rate origin ≠ 0 := by dsimp [rate,timeRate]; positivity
  have bn : (block origin).det ≠ 0 := (gram_positive rn (fitted_transverse tube label (small.trans (by norm_num)) rs ze)).det_pos.ne'
  have rc : ContinuousAt rate origin := by dsimp [rate,timeRate]; fun_prop (disch := positivity)
  have bc : ContinuousAt block origin := by
    apply continuousAt_pi.mpr; intro row
    apply continuousAt_pi.mpr; intro col
    change ContinuousAt (fun arg => ⟪velocity ray arg row,velocity ray arg col⟫_ℝ + if row = 0 ∧ col = 0 then (rate arg)⁻¹ ^ 2 else 0) origin
    apply ((velocity_cont rs row).inner (velocity_cont rs col)).add
    split_ifs
    · exact (rc.inv₀ rn).pow 2
    · exact continuousAt_const
  have dc : ContinuousAt (fun arg => (block arg).det) origin := continuous_id.matrix_det.continuousAt.comp (f := block) bc
  have ic : ContinuousAt (fun arg => (block arg)⁻¹) origin :=
    (continuousAt_matrix_inv _ (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ bn)).comp (f := block) bc
  let length := fun arg : Joint => √(quadratic (block arg)⁻¹ (velocity value arg))
  have lc : ContinuousAt length origin := by
    have qc : Continuous (fun pair : SqMat 3 × Triple => quadratic pair.1 pair.2) := by
      unfold quadratic Matrix.mulVec dotProduct; fun_prop
    exact (qc.continuousAt.comp (f := fun arg => ((block arg)⁻¹,velocity value arg))
      (ic.prodMk (continuousAt_pi.mpr (velocity_cont vs)))).sqrt
  refine ⟨value,length,vs.continuousAt,lc,?_⟩
  filter_upwards [eventually_eventually_nhds.mpr agree,rs.eventually (by decide),vs.eventually (by decide),dc.eventually_ne bn]
    with arg near rr vr det buf valid height
  have incl : ContinuousAt (fun q : Triple => (arg.1,q)) arg.2 := continuousAt_const.prodMk continuousAt_id
  have localRay : (fun q => ray (arg.1,q)) =ᶠ[𝓝 arg.2] rayAt (Section data dim arg.1) := by
    filter_upwards [incl.tendsto near] with q h using (h buf).1
  have localValue : (fun q => value (arg.1,q)) =ᶠ[𝓝 arg.2] valueAtPos dim (Section data dim arg.1) := by
    filter_upwards [incl.tendsto near,(continuous_apply (1:Fin 3)).continuousAt.eventually_mem (Ioo_mem_nhds valid.1 valid.2)] with q h inside using (h buf).2 inside
  have action := block_action param (active_column (rr.differentiableAt (by decide)) localRay)
  have cov := invariant_covector (vr.differentiableAt (by decide)) localValue
  have met := FoldedFinePrescribedVolume.buffered_metric (time := arg.2 0) buf hp.le valid (height.le.trans (by norm_num))
  refine ⟨localValue.eq_of_nhds,?_⟩
  change _ = √(quadratic (tubeMetric _ param (full arg.2))⁻¹
    (coordinateDeriv (valueAtPos dim (Section data dim arg.1) ∘ read) (full arg.2)))
  rw [cov]
  exact congrArg Real.sqrt (inverse_restrict action (isUnit_iff_ne_zero.mpr det) (isUnit_iff_ne_zero.mpr met.det_pos.ne') _).symm

end Cartan.FoldedCenterRowSlopeChart
