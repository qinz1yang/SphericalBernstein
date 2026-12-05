import Cartan.Lib.HolderFieldCalculus
import Cartan.Lib.SeparatedEvaluationDerivative

noncomputable section

namespace Cartan.HolderSuperpositionDifferentiability

open Set Filter HolderFieldCalculus PhysicalHolderAmbient
open scoped NNReal Topology ContDiff

variable {Space Input Output : Type*} [NormedAddCommGroup Space] [NormedSpace ℝ Space]
  [NormedAddCommGroup Input] [NormedSpace ℝ Input] [NormedAddCommGroup Output] [NormedSpace ℝ Output]

def compose {func : Input → Output} {cap : ℝ≥0} (lip : LipschitzWith cap func)
    (field : Fields Space Input) : Fields Space Output :=
  pack (field := fun x => func (field x)) (bound := ‖func 0‖ + cap * ‖field‖) (by positivity) (fun x => by
    have delta := lip.dist_le_mul (field x) 0
    rw [dist_eq_norm, dist_zero_right] at delta
    have bound := delta.trans (mul_le_mul_of_nonneg_left (norm_contDiffHolderSpace_apply_le field x) cap.coe_nonneg)
    linarith [norm_sub_norm_le (func (field x)) (func 0)]) (fun x y => by
    have delta := lip.dist_le_mul (field x) (field y)
    rw [dist_eq_norm, dist_eq_norm] at delta
    exact (delta.trans (mul_le_mul_of_nonneg_left (oscillation field x y) cap.coe_nonneg)).trans
      (by nlinarith [mul_nonneg (norm_nonneg (func 0)) (weight_nonneg x y)]) )

theorem mixed_difference {func : Input → Output} (diff : Differentiable ℝ func) {cap : ℝ≥0}
    (lip : LipschitzWith cap (fderiv ℝ func)) (left right step : Input) :
    ‖(func (left + step) - func left) - (func (right + step) - func right)‖ ≤
      (cap * ‖step‖) * ‖left - right‖ := by
  let shifted (x : Input) := func (x + step) - func x
  have deriv (x : Input) : HasFDerivAt shifted (fderiv ℝ func (x + step) - fderiv ℝ func x) x := by
    exact ((hasFDerivAt_comp_add_right step).mpr (diff (x + step)).hasFDerivAt).sub (diff x).hasFDerivAt
  apply (convex_univ : Convex ℝ (univ : Set Input)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun x _ => (deriv x).hasFDerivWithinAt) _ (mem_univ right) (mem_univ left)
  intro x _
  simpa only [dist_eq_norm, add_sub_cancel_left] using lip.dist_le_mul (x + step) x

theorem difference_norm {func : Input → Output} {cap slope : ℝ≥0} (lip : LipschitzWith cap func)
    (diff : Differentiable ℝ func) (lipDeriv : LipschitzWith slope (fderiv ℝ func)) (left right : Fields Space Input) :
    ‖compose lip left - compose lip right‖ ≤ (2 * (cap + slope * ‖right‖)) * ‖left - right‖ := by
  let change := left - right
  let bound : ℝ := (cap + slope * ‖right‖) * ‖change‖
  have stepEq (x : Space) : right x + change x = left x := by change right x + (left x - right x) = _; abel
  apply (norm_bound _ (bound := bound) (by dsimp [bound]; positivity) ?_ ?_).trans_eq (by dsimp [bound, change]; ring)
  · intro x
    change ‖func (left x) - func (right x)‖ ≤ _
    have delta := lip.dist_le_mul (left x) (right x)
    rw [dist_eq_norm, dist_eq_norm] at delta
    have h := delta.trans (mul_le_mul_of_nonneg_left (norm_contDiffHolderSpace_apply_le change x) cap.coe_nonneg)
    exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg slope.coe_nonneg (norm_nonneg _))) (norm_nonneg _))
  · intro x y
    change ‖(func (left x) - func (right x)) - (func (left y) - func (right y))‖ ≤ _
    have first := lip.dist_le_mul (right x + change x) (right x + change y)
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, stepEq] at first
    have mixed := mixed_difference diff lipDeriv (right x) (right y) (change y)
    rw [stepEq] at mixed
    have sep : (func (left x) - func (right x)) - (func (left y) - func (right y)) =
        (func (left x) - func (right x + change y)) +
        ((func (right x + change y) - func (right x)) - (func (left y) - func (right y))) := by abel
    rw [sep]
    apply (norm_add_le ..).trans
    apply (add_le_add first mixed).trans
    calc
      _ ≤ cap * (‖change‖ * weight x y) + (slope * ‖change‖) * (‖right‖ * weight x y) := by
        gcongr
        · exact oscillation change x y
        · exact norm_contDiffHolderSpace_apply_le change y
        · exact oscillation right x y
      _ = _ := by dsimp [bound]; ring

theorem continuous_compose {func : Input → Output} {cap slope : ℝ≥0} (lip : LipschitzWith cap func)
    (diff : Differentiable ℝ func) (lipDeriv : LipschitzWith slope (fderiv ℝ func)) :
    Continuous (compose (Space := Space) lip) := by
  apply continuous_iff_continuousAt.mpr
  intro base
  rw [Metric.continuousAt_iff]
  intro epsilon positive
  let factor : ℝ := 2 * (cap + slope * ‖base‖)
  have nonneg : 0 ≤ factor := by dsimp [factor]; positivity
  refine ⟨epsilon / (factor + 1), by positivity, fun {value} near => ?_⟩
  rw [dist_eq_norm] at near ⊢
  have h := (lt_div_iff₀ (by linarith : 0 < factor + 1)).mp near
  exact (difference_norm lip diff lipDeriv value base).trans_lt (by change factor * ‖value - base‖ < epsilon; nlinarith [norm_nonneg (value - base)])

theorem compact_lipschitz {func : Input → Output} (smooth : ContDiff ℝ 1 func) (supp : HasCompactSupport func) :
    ∃ cap : ℝ≥0, LipschitzWith cap func := by
  obtain ⟨bound, hb⟩ := (supp.fderiv (𝕜 := ℝ)).exists_bound_of_continuous (smooth.continuous_fderiv (by decide))
  let cap : ℝ≥0 := ⟨bound, (norm_nonneg _).trans (hb 0)⟩
  exact ⟨cap, lipschitzWith_of_nnnorm_fderiv_le (smooth.differentiable (by decide)) (fun x => NNReal.coe_le_coe.mp (hb x))⟩

theorem smooth_superposition [CompleteSpace Output] {func : Input → Output} (smooth : ContDiff ℝ ∞ func)
    (supp : HasCompactSupport func) : ∃ transform : Fields Space Input → Fields Space Output,
    ContDiff ℝ 1 transform ∧ ∀ field x, transform field x = func (field x) := by
  have first : ContDiff ℝ ∞ (fderiv ℝ func) := smooth.fderiv_right (by simp)
  have second : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ func)) := first.fderiv_right (by simp)
  obtain ⟨cap, lip⟩ := compact_lipschitz (smooth.of_le (by simp)) supp
  obtain ⟨slope, lipD⟩ := compact_lipschitz (first.of_le (by simp)) (supp.fderiv (𝕜 := ℝ))
  obtain ⟨hess, lipDD⟩ := compact_lipschitz (second.of_le (by simp)) ((supp.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ))
  let derivative (field : Fields Space Input) := applyOperator (compose lipD field)
  have cont : Continuous derivative := applyOperator.continuous.comp (continuous_compose lipD (first.differentiable (by simp)) lipDD)
  refine ⟨compose lip, ?_, fun _ _ => rfl⟩
  apply contDiff_iff_contDiffAt.mpr
  intro base
  refine contDiffAt_one_iff.mpr ⟨derivative, univ, univ_mem, cont.continuousOn, fun x _ => ?_⟩
  apply SeparatedEvaluationDerivative.hasFDerivAt (fun pos : Space => pointEval pos)
    (fun eq => contDiffHolderSpace_ext eq) (compose lip) derivative cont _ x
  intro x pos
  change HasFDerivAt (func ∘ (pointEval pos : Fields Space Input →L[ℝ] Input))
    ((fderiv ℝ func (x pos)).comp (pointEval pos)) x
  exact ((smooth.differentiable (by simp) (x pos)).hasFDerivAt.comp x (pointEval pos).hasFDerivAt)

end Cartan.HolderSuperpositionDifferentiability
