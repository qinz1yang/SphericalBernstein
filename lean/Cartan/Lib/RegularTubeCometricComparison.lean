import Cartan.Lib.RegularTubeLevelCharts
import Cartan.Lib.FoldedTubeDualCoordinate

noncomputable section

open Set Filter Function Topology
open scoped ContDiff InnerProductSpace

namespace Cartan.RegularTubeCometricComparison

open Folded FoldedCenterPreparation FoldedSixJetRowChart FoldedInvariantTubeJetMetric
open FoldedFrozenTubeLocalChart FoldedFrozenTubeSamples FoldedFrozenTubeGradient FoldedBarrierFittedRegularity
open FoldedBarrierRawEuler (wall)
open SharpContinuation (parameter)

set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
attribute [local irreducible] Folded.roundSection Folded.fittedRows

def dualLength (param : ℝ) (sectionMap : Field (Vec 4)) (model : Triple → ℝ) (pos : Triple) :=
  √(quadratic (tubeMetric (sectionSlice sectionMap) param (full pos))⁻¹ (coordinateDeriv (model ∘ read) (full pos)))

theorem fitted_gram_positive {data : MovingData} {dim : ℕ} (hp : 0 < parameter dim)
    (tube : BufferedTube data (parameter dim)) (cylinder : CylinderBounds data (parameter dim))
    {pos : Triple} (label : pos 1 ∈ Icc (0:ℝ) wall) (small : |pos 2| ≤ 1/2^22)
    {ray : Joint → Vec 3} (smooth : ContDiffAt ℝ 1 ray (0,pos))
    (agrees : (fun coord => ray (0,coord)) =ᶠ[𝓝 pos] rayAt (Section data dim 0)) :
    (gramBlock (timeRate (parameter dim) (pos 0)) (velocity ray (0,pos))).PosDef := by
  let param := parameter dim
  let pts := angularSlice data param
  have germ : (fun coord => ray (0,coord)) =ᶠ[𝓝 pos] fun coord => parallelSlice pts (coord 0) (coord 1) (coord 2) := by
    rw [section_zero] at agrees
    change (fun coord => ray (0,coord)) =ᶠ[𝓝 pos] (fun coord => parallelSlice (sectionSlice (fitted data param)) (coord 0) (coord 1) (coord 2)) at agrees
    rw [FoldedFittedCenterHessian.fitted_slice] at agrees
    exact agrees
  have labelCol : deriv (fun z => parallelSlice pts (pos 0) z (pos 2)) (pos 1) = velocity ray (0,pos) 1 := by
    simpa [Function.update] using (velocity_deriv (smooth.differentiableAt (by decide)) germ 1).deriv
  have angleCol : deriv (parallelSlice pts (pos 0) (pos 1)) (pos 2) = velocity ray (0,pos) 2 := by
    simpa [Function.update] using (velocity_deriv (smooth.differentiableAt (by decide)) germ 2).deriv
  have chart := Proof.folded_square_reference_chart data param tube (FoldedRadialRowSection.fitted_descent tube)
  have frame := FoldedContactRegularFrame.of_regular param (FoldedFittedCenterHessian.fitted_smooth tube (pos 0,pos 1))
    (Eventually.of_forall (FoldedHessianMeridianCharts.fitted_unit data tube))
    (norm_pos_iff.mp (FoldedHessianMeridianCharts.fitted_length (site := (pos 0,pos 1)) chart (chamber_mem label)))
  have angleNz : velocity ray (0,pos) 2 ≠ 0 := by
    intro zero
    have hd := FoldedTubeDualCoordinate.height_derivative pts (pos 0) (pos 1) (pos 2)
    have eqn := congrArg (fun vec : Vec 3 => ⟪vec,sliceNormal pts (pos 0) (pos 1)⟫_ℝ) (hd.deriv.symm.trans (angleCol.trans zero))
    have perp : ⟪pts (pos 0) (pos 1),sliceNormal pts (pos 0) (pos 1)⟫_ℝ = 0 := frame.pointNormal
    have unit : ‖sliceNormal pts (pos 0) (pos 1)‖ = 1 := frame.normalUnit
    simp only [FoldedTubeDualCoordinate.heightVelocity,inner_add_left,real_inner_smul_left,perp,mul_zero,zero_add,
      real_inner_self_eq_norm_sq,unit,one_pow,mul_one,inner_zero_left] at eqn
    have hc := Real.abs_cos_sub_cos_le (pos 2) 0
    rw [Real.cos_zero,sub_zero,eqn] at hc
    norm_num at hc
    linarith only [hc,small]
  apply gram_positive (by unfold timeRate; positivity)
  intro first second zero
  have firstZero : first = 0 := by
    by_contra hn
    have normed := congrArg (fun vec : Vec 3 => first⁻¹ • vec) zero
    simp only [smul_add,smul_smul,inv_mul_cancel₀ hn,one_smul,smul_zero] at normed
    apply column_ne hp tube chart cylinder (pos 0) label (small.trans (by norm_num)) (first⁻¹ * second)
    change deriv (fun z => parallelSlice pts (pos 0) z (pos 2)) (pos 1) + _ • deriv (parallelSlice pts (pos 0) (pos 1)) (pos 2) = 0
    rwa [labelCol,angleCol]
  exact ⟨firstZero,(smul_eq_zero.mp (by simpa [firstZero] using zero : second • velocity ray (0,pos) 2 = 0)).resolve_right angleNz⟩

theorem compare {data : MovingData} {dim : ℕ} (dimension : 8 ≤ dim) (tube : BufferedTube data (parameter dim))
    (cylinder : CylinderBounds data (parameter dim)) {pos : Triple} (label : pos 1 ∈ Icc (0:ℝ) wall)
    (small : |pos 2| ≤ 1/2^22) {model : Field (Vec 4) → Triple → ℝ} {value : Joint → ℝ}
    (valueSmooth : ContDiffAt ℝ 1 value (0,pos)) (valueReads : ∀ᶠ arg in 𝓝 (0,pos),
      SectionBuffer (Section data dim arg.1) → regular arg.2 → narrow arg.2 → value arg = model (Section data dim arg.1) arg.2) :
    ∃ length : Joint → ℝ, ContinuousAt length (0,pos) ∧ ∀ᶠ arg in 𝓝 (0,pos), SectionBuffer (Section data dim arg.1) →
      regular arg.2 → narrow arg.2 →
      let actual := dualLength (parameter dim) (Section data dim arg.1) (model (Section data dim arg.1)) arg.2
      actual ≤ length arg ∧ (arg.1 = 0 → actual = length arg) := by
  let param := parameter dim
  let origin : Joint := (0,pos)
  have hp : 0 < param := (FoldedBracketingCoefficients.parameters dimension).1
  obtain ⟨ray,_,rs,_,agree⟩ := FoldedFrozenTubeLocalChart.local_chart dimension tube cylinder label small
  have zb : SectionBuffer (Section data dim 0) := section_zero data dim ▸ FoldedCapRowCurvatureControl.fitted_section_buffer tube
  have inc : ContinuousAt (fun coord : Triple => ((0:Parameter),coord)) pos := continuousAt_const.prodMk continuousAt_id
  have eqn : (fun coord => ray (0,coord)) =ᶠ[𝓝 pos] rayAt (Section data dim 0) := by
    filter_upwards [inc.tendsto agree] with coord eqn using (eqn zb).1
  let rate := fun arg : Joint => timeRate param (arg.2 0)
  let block := fun arg : Joint => gramBlock (rate arg) (velocity ray arg)
  have rne : rate origin ≠ 0 := by dsimp [rate,timeRate]; positivity
  have bn : (block origin).det ≠ 0 := (fitted_gram_positive hp tube cylinder label small rs eqn).det_pos.ne'
  have rateC : ContinuousAt rate origin := by unfold rate timeRate; fun_prop (disch := positivity)
  have bc : ContinuousAt block origin := by
    apply continuousAt_pi.mpr; intro row
    apply continuousAt_pi.mpr; intro col
    change ContinuousAt (fun arg => ⟪velocity ray arg row,velocity ray arg col⟫_ℝ + if row = 0 ∧ col = 0 then (rate arg)⁻¹ ^ 2 else 0) origin
    apply ((velocity_cont rs row).inner (velocity_cont rs col)).add
    split_ifs
    · exact (rateC.inv₀ rne).pow 2
    · exact continuousAt_const
  have dc := continuous_id.matrix_det.continuousAt.comp (f := block) bc
  have ic : ContinuousAt (fun arg => (block arg)⁻¹) origin :=
    (continuousAt_matrix_inv _ (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ bn)).comp (f := block) bc
  let length := fun arg : Joint => √(quadratic (block arg)⁻¹ (velocity value arg))
  have universal : Continuous (fun pair : SqMat 3 × Triple => quadratic pair.1 pair.2) := by
    unfold quadratic Matrix.mulVec dotProduct; fun_prop
  refine ⟨length,(universal.continuousAt.comp (f := fun arg => ((block arg)⁻¹,velocity value arg))
    (ic.prodMk (continuousAt_pi.mpr (velocity_cont valueSmooth)))).sqrt,?_⟩
  filter_upwards [eventually_eventually_nhds.mpr agree,eventually_eventually_nhds.mpr valueReads,
    rs.eventually (by decide),valueSmooth.eventually (by decide),dc.eventually_ne bn] with arg near reads rr vr det buffer valid short
  have incl : ContinuousAt (fun coord : Triple => (arg.1,coord)) arg.2 := continuousAt_const.prodMk continuousAt_id
  have localRay : (fun coord => ray (arg.1,coord)) =ᶠ[𝓝 arg.2] rayAt (Section data dim arg.1) := by
    filter_upwards [incl.tendsto near] with coord eqn using (eqn buffer).1
  have localValue : (fun coord => value (arg.1,coord)) =ᶠ[𝓝 arg.2] model (Section data dim arg.1) := by
    filter_upwards [incl.tendsto reads,(continuous_apply (1:Fin 3)).continuousAt.eventually_mem (Ioo_mem_nhds valid.1 valid.2),
      ((continuous_apply (2:Fin 3)).continuousAt.abs).eventually_lt continuousAt_const short] with coord eqn valid short using eqn buffer valid short
  have action := block_action param (active_column (rr.differentiableAt (by decide)) localRay)
  have cov := invariant_covector (vr.differentiableAt (by decide)) localValue
  have unit : IsUnit (block arg).det := isUnit_iff_ne_zero.mpr det
  dsimp only [dualLength]; rw [cov]
  refine ⟨gradient_le action unit _,?_⟩
  intro zero
  have met : IsUnit (tubeMetric (sectionSlice (Section data dim arg.1)) param (full arg.2)).det := by
    rw [zero]; exact fitted_metric_unit cylinder valid short
  exact congrArg Real.sqrt (inverse_restrict action unit met _)

end Cartan.RegularTubeCometricComparison
