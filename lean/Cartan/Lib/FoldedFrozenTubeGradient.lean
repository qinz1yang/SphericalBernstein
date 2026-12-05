import Cartan.Lib.FoldedFrozenTubeLocalChart

noncomputable section

open Set Filter Function Topology
open scoped ContDiff InnerProductSpace

namespace Cartan.FoldedFrozenTubeGradient

open Folded FoldedCenterPreparation FoldedSquareTube FoldedSixJetRowChart FoldedInvariantTubeJetMetric FoldedFrozenTubeSamples
open FoldedFrozenTubeLocalChart FoldedBarrierFittedRegularity
open FoldedBarrierRawEuler (wall)

set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
attribute [local irreducible] Folded.roundSection Folded.fittedRows FoldedSlabPrescribedForce.frozenForce

theorem section_zero (data : MovingData) (dim : ℕ) : Section data dim 0 = fitted data (SharpContinuation.parameter dim) := by
  simp only [Section,sectionAt,rowsAt_zero,fitted]

theorem fitted_metric_unit {data : MovingData} {dim : ℕ} (cylinder : CylinderBounds data (SharpContinuation.parameter dim))
    {pos : Triple} (valid : regular pos) (size : narrow pos) :
    IsUnit (tubeMetric (sectionSlice (Section data dim 0)) (SharpContinuation.parameter dim) (full pos)).det := by
  rw [section_zero,FoldedFittedCenterHessian.fitted_slice]
  by_contra bad
  have lower : 1 ≤ ((tubeMetric (angularSlice data (SharpContinuation.parameter dim)) (SharpContinuation.parameter dim) (full pos))⁻¹) 2 2 :=
    (cylinder.metric (pos 0) (pos 1) (pos 2) valid (size.le.trans (by norm_num))).1
  rw [Matrix.nonsing_inv_apply_not_isUnit _ bad] at lower
  norm_num at lower

private theorem fitted_columns {data : MovingData} {dim : ℕ} (hp : 0 < SharpContinuation.parameter dim)
    (tube : BufferedTube data (SharpContinuation.parameter dim)) (cylinder : CylinderBounds data (SharpContinuation.parameter dim))
    {pos : Triple} (label : pos 1 ∈ Icc (0:ℝ) wall) (size : |pos 2| ≤ 1 / 2^22)
    {ray : Joint → Vec 3} (rs : ContDiffAt ℝ 1 ray (0,pos))
    (eqn : (fun q => ray (0,q)) =ᶠ[𝓝 pos] rayAt (Section data dim 0)) :
    ∀ first second : ℝ, first • velocity ray (0,pos) 1 + second • velocity ray (0,pos) 2 = 0 → first = 0 ∧ second = 0 := by
  let param := SharpContinuation.parameter dim
  let pts := angularSlice data param
  rw [section_zero] at eqn
  have eg : (fun q => ray (0,q)) =ᶠ[𝓝 pos] fun q => parallelSlice pts (q 0) (q 1) (q 2) := by
    change (fun q => ray (0,q)) =ᶠ[𝓝 pos] (fun q => parallelSlice (sectionSlice (fitted data param)) (q 0) (q 1) (q 2)) at eqn
    rw [FoldedFittedCenterHessian.fitted_slice] at eqn
    exact eqn
  have labelEq : deriv (fun z => parallelSlice pts (pos 0) z (pos 2)) (pos 1) = velocity ray (0,pos) 1 := by
    simpa [Function.update] using (velocity_deriv (rs.differentiableAt (by decide)) eg 1).deriv
  have angleEq : deriv (parallelSlice pts (pos 0) (pos 1)) (pos 2) = velocity ray (0,pos) 2 := by
    simpa [Function.update] using (velocity_deriv (rs.differentiableAt (by decide)) eg 2).deriv
  have chart := Proof.folded_square_reference_chart data param tube (FoldedRadialRowSection.fitted_descent tube)
  have frame := FoldedContactRegularFrame.of_regular param (FoldedFittedCenterHessian.fitted_smooth tube (pos 0,pos 1))
    (Eventually.of_forall (FoldedHessianMeridianCharts.fitted_unit data tube))
    (norm_pos_iff.mp (FoldedHessianMeridianCharts.fitted_length (site := (pos 0,pos 1)) chart (chamber_mem label)))
  have anglePath : HasDerivAt (parallelSlice pts (pos 0) (pos 1))
      ((-Real.sin (pos 2)) • pts (pos 0) (pos 1) + Real.cos (pos 2) • sliceNormal pts (pos 0) (pos 1)) (pos 2) :=
    ((Real.hasDerivAt_cos _).smul_const _).add ((Real.hasDerivAt_sin _).smul_const _)
  have rayNe : velocity ray (0,pos) 2 ≠ 0 := by
    intro hz
    have sumZero := anglePath.deriv.symm.trans (angleEq.trans hz)
    have eq := congrArg (fun vec : Vec 3 => ⟪vec,sliceNormal pts (pos 0) (pos 1)⟫_ℝ) sumZero
    have pointNormal : ⟪pts (pos 0) (pos 1),sliceNormal pts (pos 0) (pos 1)⟫_ℝ = 0 := frame.pointNormal
    have unit : ‖sliceNormal pts (pos 0) (pos 1)‖ = 1 := frame.normalUnit
    simp only [inner_add_left,real_inner_smul_left,pointNormal,mul_zero,zero_add,real_inner_self_eq_norm_sq,unit,one_pow,mul_one,inner_zero_left] at eq
    have hc : |Real.cos (pos 2) - 1| ≤ |pos 2| := by simpa only [Real.cos_zero,sub_zero] using Real.abs_cos_sub_cos_le (pos 2) 0
    linarith only [eq,(abs_le.mp hc).1,size]
  intro first second vanish
  have firstZero : first = 0 := by
    by_contra hn
    have eq := congrArg (fun vec : Vec 3 => first⁻¹ • vec) vanish
    simp only [smul_add,smul_smul,inv_mul_cancel₀ hn,one_smul,smul_zero] at eq
    have nz := column_ne hp tube chart cylinder (pos 0) label (size.trans (by norm_num) : |pos 2| ≤ 1/100) (first⁻¹ * second)
    apply nz
    change deriv (fun z => parallelSlice pts (pos 0) z (pos 2)) (pos 1) + _ • deriv (parallelSlice pts (pos 0) (pos 1)) (pos 2) = 0
    rwa [labelEq,angleEq]
  exact ⟨firstZero,(smul_eq_zero.mp (by simpa [firstZero] using vanish : second • velocity ray (0,pos) 2 = 0)).resolve_right rayNe⟩

theorem gradient_chart {data : MovingData} {dim : ℕ} (dimension : 8 ≤ dim)
    (tube : BufferedTube data (SharpContinuation.parameter dim)) (cylinder : CylinderBounds data (SharpContinuation.parameter dim))
    {pos : Triple} (label : pos 1 ∈ Icc (0:ℝ) wall) (size : |pos 2| ≤ 1/2^22) :
    ∃ value length : Joint → ℝ, ContinuousAt value (0,pos) ∧ ContinuousAt length (0,pos) ∧
      ∀ᶠ arg in 𝓝 (0,pos), SectionBuffer (Section data dim arg.1) → regular arg.2 →
        value arg = valueAt dim (Section data dim arg.1) arg.2 ∧ gradientAt dim (Section data dim arg.1) arg.2 ≤ length arg ∧
        (IsUnit (tubeMetric (sectionSlice (Section data dim arg.1)) (SharpContinuation.parameter dim) (full arg.2)).det →
          gradientAt dim (Section data dim arg.1) arg.2 = length arg) := by
  let param := SharpContinuation.parameter dim
  let origin : Joint := (0,pos)
  obtain ⟨ray,value,rs,vs,agree⟩ := FoldedFrozenTubeLocalChart.local_chart dimension tube cylinder label size
  have hp : 0 < param := (FoldedBracketingCoefficients.parameters dimension).1
  have zb : SectionBuffer (Section data dim 0) := section_zero data dim ▸ FoldedCapRowCurvatureControl.fitted_section_buffer tube
  have inc : ContinuousAt (fun q : Triple => ((0:Parameter),q)) pos := continuousAt_const.prodMk continuousAt_id
  have eqn : (fun q => ray (0,q)) =ᶠ[𝓝 pos] rayAt (Section data dim 0) := by
    filter_upwards [inc.tendsto agree] with q eqn using (eqn zb).1
  let rate := fun arg : Joint => timeRate param (arg.2 0)
  let block := fun arg : Joint => gramBlock (rate arg) (velocity ray arg)
  have rne : rate origin ≠ 0 := by dsimp [rate,timeRate]; positivity
  have bn : (block origin).det ≠ 0 := (gram_positive rne (fitted_columns hp tube cylinder label size rs eqn)).det_pos.ne'
  have rateC : ContinuousAt rate origin := by
    have tc : Continuous (fun arg : Joint => arg.2 0) := (continuous_apply (0:Fin 3)).comp continuous_snd
    have ec : ContinuousAt (fun arg : Joint => Real.exp (2 * arg.2 0)) origin :=
      (Real.continuous_exp.comp (continuous_const.mul tc)).continuousAt
    unfold rate timeRate
    exact (continuousAt_const.add (continuousAt_const.div ec (Real.exp_pos _).ne')).sqrt
  have bc : ContinuousAt block origin := by
    apply continuousAt_pi.mpr; intro row
    apply continuousAt_pi.mpr; intro col
    change ContinuousAt (fun arg => ⟪velocity ray arg row,velocity ray arg col⟫_ℝ + if row = 0 ∧ col = 0 then (rate arg)⁻¹ ^ 2 else 0) origin
    apply ((velocity_cont rs row).inner (velocity_cont rs col)).add
    split_ifs
    · exact (rateC.inv₀ rne).pow 2
    · exact continuousAt_const
  have dc : ContinuousAt (fun arg => (block arg).det) origin := continuous_id.matrix_det.continuousAt.comp (f := block) bc
  have ic : ContinuousAt (fun arg => (block arg)⁻¹) origin :=
    (continuousAt_matrix_inv _ (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ bn)).comp (f := block) bc
  let length := fun arg : Joint => √(quadratic (block arg)⁻¹ (velocity value arg))
  have lc : ContinuousAt length origin := by
    have universal : Continuous (fun pair : SqMat 3 × Triple => quadratic pair.1 pair.2) := by
      unfold quadratic Matrix.mulVec dotProduct
      fun_prop
    exact (universal.continuousAt.comp (f := fun arg => ((block arg)⁻¹,velocity value arg))
      (ic.prodMk (continuousAt_pi.mpr (velocity_cont vs)))).sqrt
  refine ⟨value,length,vs.continuousAt,lc,?_⟩
  filter_upwards [eventually_eventually_nhds.mpr agree, rs.eventually (by decide),vs.eventually (by decide),dc.eventually_ne bn] with arg near rr vr det buffer valid
  have incl : ContinuousAt (fun q : Triple => (arg.1,q)) arg.2 := continuousAt_const.prodMk continuousAt_id
  have localRay : (fun q => ray (arg.1,q)) =ᶠ[𝓝 arg.2] rayAt (Section data dim arg.1) := by
    filter_upwards [incl.tendsto near] with q h using (h buffer).1
  have localValue : (fun q => value (arg.1,q)) =ᶠ[𝓝 arg.2] valueAt dim (Section data dim arg.1) := by
    filter_upwards [incl.tendsto near,(continuous_apply (1:Fin 3)).continuousAt.eventually_mem (Ioo_mem_nhds valid.1 valid.2)] with q h inside using (h buffer).2 inside
  have action := block_action param (active_column (rr.differentiableAt (by decide)) localRay)
  have cov := invariant_covector (vr.differentiableAt (by decide)) localValue
  have unit : IsUnit (block arg).det := isUnit_iff_ne_zero.mpr det
  refine ⟨localValue.self_of_nhds,?_,?_⟩
  · unfold gradientAt; rw [cov]; exact gradient_le action unit _
  · intro met
    unfold gradientAt; rw [cov]; exact congrArg Real.sqrt (inverse_restrict action unit met _)

end Cartan.FoldedFrozenTubeGradient
