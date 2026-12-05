import Mathlib

noncomputable section

open MeasureTheory Set

namespace Cartan.CylinderIntervalVariance

theorem increment_sq {height slope : ℝ → ℝ} (derivative : ∀ point, HasDerivAt height (slope point) point)
    (regular : Continuous slope) {left right : ℝ} (order : left ≤ right) :
    (height right - height left) ^ 2 ≤ (right - left) * ∫ point in left..right, slope point ^ 2 := by
  rcases order.eq_or_lt with rfl | strict
  · simp
  let secant := (height right - height left) / (right - left)
  have nonneg := intervalIntegral.integral_nonneg_of_forall (μ := volume) strict.le
    (f := fun point => slope point ^ 2 - (2 * secant) * slope point + secant ^ 2)
    (fun point => by nlinarith [sq_nonneg (slope point - secant)])
  rw [intervalIntegral.integral_add, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun point _ => derivative point)
      (regular.intervalIntegrable _ _)] at nonneg
  · have width := sub_pos.mpr strict
    have hs : secant * (right - left) = height right - height left := div_mul_cancel₀ _ width.ne'
    simp only [smul_eq_mul] at nonneg
    nlinarith [mul_nonneg width.le nonneg, congrArg (fun value : ℝ => value ^ 2) hs]
  all_goals apply Continuous.intervalIntegrable <;> fun_prop

private theorem weighted_increment {height slope weight : ℝ → ℝ}
    (derivative : ∀ point, HasDerivAt height (slope point) point) (regular : Continuous slope)
    (continuous_weight : Continuous weight) {start left right stop floor : ℝ}
    (hl : start ≤ left) (order : left ≤ right) (hr : right ≤ stop)
    (pos : ∀ point ∈ Icc start stop, 0 ≤ weight point)
    (floor_pos : 0 ≤ floor) (floor_le : ∀ point ∈ Icc left right, floor ≤ weight point) :
    floor * (height right - height left) ^ 2 ≤ (right - left) *
      ∫ point in start..stop, weight point * slope point ^ 2 := by
  have local_bound : (∫ point in left..right, floor * slope point ^ 2) ≤
      ∫ point in left..right, weight point * slope point ^ 2 := by
    apply intervalIntegral.integral_mono_on order
      ((continuous_const.mul (regular.pow 2)).intervalIntegrable _ _)
      ((continuous_weight.mul (regular.pow 2)).intervalIntegrable _ _)
    intro point member
    exact mul_le_mul_of_nonneg_right (floor_le _ member) (sq_nonneg _)
  rw [intervalIntegral.integral_const_mul] at local_bound
  have full := intervalIntegral.integral_mono_interval hl order hr (f := fun point => weight point * slope point ^ 2)
    (μ := volume) (by
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := start) (b := stop))] with point hp
      exact mul_nonneg (pos point ⟨hp.1.le, hp.2⟩) (sq_nonneg _))
    ((continuous_weight.mul (regular.pow 2)).intervalIntegrable _ _)
  have step := mul_le_mul_of_nonneg_left (increment_sq derivative regular order) floor_pos
  have enlarge := mul_le_mul_of_nonneg_left (local_bound.trans full) (sub_nonneg.mpr order)
  linarith

private theorem left_distance_integral (anchor factor : ℝ) :
    (∫ point in (0 : ℝ)..anchor, (anchor - point) * factor) = anchor ^ 2 / 2 * factor := by
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub
    (f := fun _ : ℝ => anchor) (g := fun point : ℝ => point)
    (continuous_const.intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _),
    intervalIntegral.integral_const, integral_id]
  simp only [smul_eq_mul]
  ring

private theorem right_distance_integral (anchor factor : ℝ) :
    (∫ point in anchor..(1 : ℝ), (point - anchor) * factor) = (1 - anchor) ^ 2 / 2 * factor := by
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub
    (f := fun point : ℝ => point) (g := fun _ : ℝ => anchor)
    (continuous_id.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_const, integral_id]
  simp only [smul_eq_mul]
  ring

theorem anchored_variance {height slope weight : ℝ → ℝ}
    (derivative : ∀ point, HasDerivAt height (slope point) point) (regular : Continuous slope)
    (continuous_weight : Continuous weight) (decreasing : Antitone weight)
    (weight_nonneg : ∀ point ∈ Icc (0 : ℝ) 1, 0 ≤ weight point)
    {anchor constant : ℝ} (anchor_mem : anchor ∈ Icc (0 : ℝ) 1) (weight_pos : 0 < weight anchor)
    (left_coeff : anchor ^ 2 / 2 * (weight 0 / weight anchor) ≤ constant)
    (right_coeff : (1 - anchor) ^ 2 / 2 ≤ constant) :
    (∫ point in (0 : ℝ)..1, weight point * (height point - height anchor) ^ 2) ≤
      constant * ∫ point in (0 : ℝ)..1, weight point * slope point ^ 2 := by
  have hc : Continuous height := continuous_iff_continuousAt.mpr fun point => (derivative point).continuousAt
  let energy := fun left right : ℝ => ∫ point in left..right, weight point * slope point ^ 2
  have hl_nn : 0 ≤ energy 0 anchor := intervalIntegral.integral_nonneg anchor_mem.1 fun point hp =>
    mul_nonneg (weight_nonneg _ ⟨hp.1, hp.2.trans anchor_mem.2⟩) (sq_nonneg _)
  have hr_nn : 0 ≤ energy anchor 1 := intervalIntegral.integral_nonneg anchor_mem.2 fun point hp =>
    mul_nonneg (weight_nonneg _ ⟨anchor_mem.1.trans hp.1, hp.2⟩) (sq_nonneg _)
  have hleft : (∫ point in (0 : ℝ)..anchor, weight point * (height point - height anchor) ^ 2) ≤
      ∫ point in (0 : ℝ)..anchor, (anchor - point) * (weight 0 / weight anchor * energy 0 anchor) := by
    apply intervalIntegral.integral_mono_on anchor_mem.1 <;> try (apply Continuous.intervalIntegrable; fun_prop)
    intro point hp
    have step := weighted_increment derivative regular continuous_weight hp.1 hp.2 (le_refl anchor)
      (fun v hv => weight_nonneg v ⟨hv.1, hv.2.trans anchor_mem.2⟩) weight_pos.le
      (fun v hv => decreasing hv.2)
    have ratio : 0 ≤ weight 0 / weight anchor := div_nonneg (weight_nonneg _ ⟨le_rfl, zero_le_one⟩) weight_pos.le
    calc
      _ ≤ weight 0 * (height point - height anchor) ^ 2 :=
        mul_le_mul_of_nonneg_right (decreasing hp.1) (sq_nonneg _)
      _ = (weight 0 / weight anchor) * (weight anchor * (height anchor - height point) ^ 2) := by
        field_simp [weight_pos.ne']; ring
      _ ≤ _ := by dsimp [energy]; linarith [mul_le_mul_of_nonneg_left step ratio]
  have hright : (∫ point in anchor..(1 : ℝ), weight point * (height point - height anchor) ^ 2) ≤
      ∫ point in anchor..(1 : ℝ), (point - anchor) * energy anchor 1 := by
    apply intervalIntegral.integral_mono_on anchor_mem.2 <;> try (apply Continuous.intervalIntegrable; fun_prop)
    intro point hp
    exact weighted_increment derivative regular continuous_weight (le_refl anchor) hp.1 hp.2
      (fun v hv => weight_nonneg v ⟨anchor_mem.1.trans hv.1, hv.2⟩)
      (weight_nonneg _ ⟨anchor_mem.1.trans hp.1, hp.2⟩) (fun v hv => decreasing hv.2)
  rw [left_distance_integral] at hleft
  rw [right_distance_integral] at hright
  have combine : energy 0 anchor + energy anchor 1 = energy 0 1 := by
    apply intervalIntegral.integral_add_adjacent_intervals <;> apply Continuous.intervalIntegrable <;> fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := anchor)
    (f := fun point => weight point * (height point - height anchor) ^ 2)
    (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop)]
  change _ ≤ constant * energy 0 1
  rw [← combine, mul_add]
  exact add_le_add (hleft.trans (by linarith [mul_le_mul_of_nonneg_right left_coeff hl_nn]))
    (hright.trans (mul_le_mul_of_nonneg_right right_coeff hr_nn))

theorem uniform_anchor {height slope : ℝ → ℝ} (derivative : ∀ point, HasDerivAt height (slope point) point)
    (regular : Continuous slope) :
    (∫ point in (0 : ℝ)..1, (height point - height (1/2)) ^ 2) ≤
      (1/8 : ℝ) * ∫ point in (0 : ℝ)..1, slope point ^ 2 := by
  simpa using anchored_variance derivative regular (weight := fun _ => (1 : ℝ)) continuous_const
    (fun _ _ _ => le_rfl) (fun _ _ => zero_le_one) (anchor := 1/2) (constant := 1/8)
    (by constructor <;> norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem focal_anchor {height slope : ℝ → ℝ} (derivative : ∀ point, HasDerivAt height (slope point) point)
    (regular : Continuous slope) :
    (∫ point in (0 : ℝ)..1, (1 - point) * (height point - height (2/5)) ^ 2) ≤
      (3/16 : ℝ) * ∫ point in (0 : ℝ)..1, (1 - point) * slope point ^ 2 := by
  exact anchored_variance derivative regular (continuous_const.sub continuous_id)
    (fun _ _ order => sub_le_sub_left order _) (fun _ hp => sub_nonneg.mpr hp.2)
    (by constructor <;> norm_num) (by norm_num) (by norm_num) (by norm_num)

end Cartan.CylinderIntervalVariance
