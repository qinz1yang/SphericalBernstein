import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.MeasureTheory.Function.LpSpace.Basic

noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped Topology

namespace Cartan.VariationalReplacementStability

theorem toLp_tendsto_of_uniformOn {pointType target : Type*} [MeasurableSpace pointType]
    [NormedAddCommGroup target] {measure : Measure pointType} {domain : Set pointType}
    (measurable : MeasurableSet domain) [IsFiniteMeasure (measure.restrict domain)]
    {power : ENNReal} [Fact (1 ≤ power)] {fields : ℕ → pointType → target} {limit : pointType → target}
    (members : ∀ index, MemLp (fields index) power (measure.restrict domain))
    (member : MemLp limit power (measure.restrict domain))
    (uniform : TendstoUniformlyOn fields limit atTop domain) :
    Tendsto (fun index => (members index).toLp (fields index)) atTop (𝓝 (member.toLp limit)) := by
  let factor : ℝ := (measureUnivNNReal (measure.restrict domain) : ℝ) ^ power.toReal⁻¹
  have nonneg : 0 ≤ factor := by dsimp [factor]; positivity
  apply Metric.tendsto_nhds.mpr
  intro tolerance positive
  have denom : 0 < factor + 1 := by linarith
  let delta := tolerance / (factor + 1)
  have posDelta : 0 < delta := div_pos positive denom
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp uniform delta posDelta] with index near
  rw [dist_eq_norm]
  calc
    _ ≤ factor * delta := by
      apply Lp.norm_le_of_ae_bound posDelta.le
      filter_upwards [Lp.coeFn_sub ((members index).toLp _) (member.toLp _), (members index).coeFn_toLp,
        member.coeFn_toLp, ae_restrict_mem measurable] with point subEq idxEq limitEq inside
      rw [subEq]
      change ‖(members index).toLp _ point - member.toLp _ point‖ ≤ delta
      rw [idxEq, limitEq, ← dist_eq_norm, dist_comm]
      exact (near point inside).le
    _ < tolerance := by
      have eq := (div_mul_cancel₀ tolerance denom.ne' : delta * (factor + 1) = tolerance)
      nlinarith

theorem uniformly_coercive_corrections {space : Type*} [NormedAddCommGroup space]
    [InnerProductSpace ℝ space] [CompleteSpace space]
    (forms : ℕ → space →L[ℝ] space →L[ℝ] ℝ) (residual : ℕ → space →L[ℝ] ℝ)
    {constant : ℝ} (positive : 0 < constant)
    (lower : ∀ index vector, constant * ‖vector‖ ^ 2 ≤ forms index vector vector)
    (small : Tendsto residual atTop (𝓝 0)) :
    ∃ correction : ℕ → space, (∀ index test, forms index (correction index) test = residual index test) ∧
      Tendsto correction atTop (𝓝 0) := by
  have coercive (index : ℕ) : IsCoercive (forms index) := ⟨constant, positive, fun vec => by
    simpa [pow_two, mul_assoc] using lower index vec⟩
  let correction := fun index => (coercive index).continuousLinearEquivOfBilin.symm
    ((toDual ℝ space).symm (residual index))
  have solves (index : ℕ) (test : space) : forms index (correction index) test = residual index test := by
    rw [← (coercive index).continuousLinearEquivOfBilin_apply]
    simp [correction]
  refine ⟨correction, solves, tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  apply squeeze_zero (fun _ => norm_nonneg _) (g := fun index => ‖residual index‖ / constant)
  · intro index
    apply (le_div_iff₀ positive).mpr
    by_cases vanish : correction index = 0
    · simp [vanish]
    have estimate := (lower index (correction index)).trans_eq (solves index (correction index))
    have upper := (le_abs_self (residual index (correction index))).trans ((residual index).le_opNorm _)
    apply le_of_mul_le_mul_right (a := ‖correction index‖) _ (norm_pos_iff.mpr vanish)
    nlinarith [estimate.trans upper]
  · simpa using small.norm.div_const constant

end Cartan.VariationalReplacementStability
