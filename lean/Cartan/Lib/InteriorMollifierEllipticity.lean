import Cartan.Lib.InteriorJetAveraging

noncomputable section

open Cartan.DivergenceJets Cartan.InteriorJetAveraging InnerProductSpace MeasureTheory

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000

namespace Cartan.InteriorMollifierEllipticity

variable {dim : ℕ} {field : Space dim → Space dim →L[ℝ] Space dim}

theorem sampled_form_control (continuous : Continuous field) {scale lower : ℝ} (point : Space dim)
    (symmetric : ∀ shift : Space dim, ‖shift‖ < 1 → ∀ first second,
      inner ℝ (field (point - scale • shift) first) second = inner ℝ first (field (point - scale • shift) second))
    (elliptic : ∀ shift : Space dim, ‖shift‖ < 1 → ∀ direction,
      lower * ‖direction‖ ^ 2 ≤ inner ℝ (field (point - scale • shift) direction) direction) :
    (∀ first second, inner ℝ (average scale field point first) second =
      inner ℝ first (average scale field point second)) ∧
    (∀ direction, lower * ‖direction‖ ^ 2 ≤ inner ℝ (average scale field point direction) direction) := by
  let evaluate := fun (first second : Space dim) =>
    (innerSL ℝ second).comp (ContinuousLinearMap.apply ℝ (Space dim) first)
  constructor
  · intro first second
    rw [← real_inner_comm (average scale field point first) second]
    change evaluate first second (average scale field point) = evaluate second first (average scale field point)
    rw [map_average _ continuous, map_average _ continuous]
    apply integral_congr_ae
    filter_upwards with shift
    by_cases zero : weight dim shift = 0
    · simp [zero]
    · apply congrArg (fun component : ℝ => weight dim shift • component)
      exact (real_inner_comm ..).trans (symmetric shift (weight_support zero) first second)
  · intro direction
    rw [← real_inner_comm (average scale field point direction) direction]
    change _ ≤ evaluate direction direction (average scale field point)
    rw [map_average _ continuous]
    calc
      _ = ∫ shift : Space dim, weight dim shift • (lower * ‖direction‖ ^ 2) := by
        rw [integral_smul_const, integral_weight, one_smul]
      _ ≤ _ := by
        apply integral_mono (weight_integrable.smul_const _) (integrable_average
          ((evaluate direction direction).continuous.comp continuous) scale point)
        intro shift
        by_cases zero : weight dim shift = 0
        · simp [zero]
        · apply mul_le_mul_of_nonneg_left _ (weight_nonneg _)
          exact (elliptic shift (weight_support zero) direction).trans_eq (real_inner_comm ..)

end Cartan.InteriorMollifierEllipticity
