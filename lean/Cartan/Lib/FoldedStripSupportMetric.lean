import Cartan.Lib.FoldedSquareTubeStability

noncomputable section

open Set
open scoped InnerProductSpace

namespace Cartan.FoldedStripSupportMetric

open FoldedSquareTube

theorem cos_lower {angle : ℝ} (small : |angle| ≤ 1 / 2) : 3 / 4 ≤ Real.cos angle := by
  have square := (sq_le_sq₀ (abs_nonneg angle) (by norm_num : (0 : ℝ) ≤ 1 / 2)).2 small
  rw [sq_abs] at square
  linarith [Real.one_sub_sq_div_two_le_cos (x := angle)]

theorem angles_from_sines {first second : ℝ} (left : |first| ≤ 1 / 2) (right : |second| ≤ 1 / 2) :
    |first - second| ≤ 2 * |Real.sin first - Real.sin second| := by
  have ordered (lo hi : ℝ) (hlo : |lo| ≤ 1 / 2) (hhi : |hi| ≤ 1 / 2) (order : lo ≤ hi) :
      hi - lo ≤ 2 * (Real.sin hi - Real.sin lo) := by
    have cmp := (convex_Icc (-(1/2) : ℝ) (1/2)).mul_sub_le_image_sub_of_le_deriv
      (f := Real.sin) (C := (1/2 : ℝ)) Real.continuous_sin.continuousOn
      (fun arg _ => (Real.hasDerivAt_sin arg).differentiableAt.differentiableWithinAt)
      (fun arg mem => by
        rw [Real.deriv_sin]
        linarith [cos_lower (abs_le.mpr (interior_subset mem : arg ∈ Icc (-(1/2) : ℝ) (1/2)))])
      lo (abs_le.mp hlo) hi (abs_le.mp hhi) order
    linarith only [cmp]
  rcases le_total first second with inc | dec
  · rw [abs_of_nonpos (sub_nonpos.mpr inc)]
    linarith [ordered first second left right inc, neg_le_abs (Real.sin first - Real.sin second)]
  · rw [abs_of_nonneg (sub_nonneg.mpr dec)]
    linarith [ordered second first right left dec, le_abs_self (Real.sin first - Real.sin second)]

private theorem supporting_half {point other normal : Vec 3} {angle : ℝ}
    (hp : ‖point‖ = 1) (ho : ‖other‖ = 1) (ha : angle ∈ heights)
    (support : 2 * |⟪normal, other - point⟫_ℝ| ≤ 2560 * ‖other - point‖ ^ 2) :
    ‖point - other‖ ^ 2 / 4 ≤ ⟪Real.cos angle • point + Real.sin angle • normal, point - other⟫_ℝ := by
  have small : |angle| ≤ 1 / 2 ^ 18 := abs_le.mpr ha
  have cosine := cos_lower (small.trans (by norm_num))
  have sine := Real.abs_sin_le_abs.trans small
  have radial : ⟪point, point - other⟫_ℝ = ‖point - other‖ ^ 2 / 2 := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, norm_sub_sq_real, hp, ho]
    ring
  rw [← neg_sub point other, inner_neg_right, abs_neg, norm_neg] at support
  have error : |Real.sin angle * ⟪normal, point - other⟫_ℝ| ≤ ‖point - other‖ ^ 2 / 8 := by
    rw [abs_mul]
    apply (mul_le_mul_of_nonneg_right sine (abs_nonneg _)).trans
    linarith only [support, sq_nonneg ‖point - other‖]
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, radial]
  linarith only [mul_le_mul_of_nonneg_right cosine (sq_nonneg ‖point - other‖),
    neg_le_abs (Real.sin angle * ⟪normal, point - other⟫_ℝ), error]

theorem feet_distance {points : Field (Vec 3)} {time : ℝ} {first second : ℝ × ℝ}
    (left : first ∈ rectangle) (right : second ∈ rectangle)
    (unit : ∀ label ∈ labels, ‖points time label‖ = 1)
    (support : ∀ label ∈ labels, ∀ other ∈ labels,
      2 * |⟪sliceNormal points time label, points time other - points time label⟫_ℝ| ≤
        2560 * ‖points time other - points time label‖ ^ 2) :
    dist (points time first.1) (points time second.1) ≤ 2 * dist (strip points time first) (strip points time second) := by
  let chord := points time first.1 - points time second.1
  have forward : ‖chord‖ ^ 2 / 4 ≤ ⟪strip points time first, chord⟫_ℝ :=
    supporting_half (unit _ left.1) (unit _ right.1) left.2 (support _ left.1 _ right.1)
  have back := supporting_half (unit _ right.1) (unit _ left.1) right.2 (support _ right.1 _ left.1)
  change ‖points time second.1 - points time first.1‖ ^ 2 / 4 ≤
    ⟪strip points time second, points time second.1 - points time first.1⟫_ℝ at back
  rw [← neg_sub (points time first.1) (points time second.1), norm_neg, inner_neg_right] at back
  change ‖chord‖ ^ 2 / 4 ≤ -⟪strip points time second, chord⟫_ℝ at back
  have schwarz := real_inner_le_norm (strip points time first - strip points time second) chord
  rw [inner_sub_left] at schwarz
  simp only [dist_eq_norm]
  change ‖chord‖ ≤ _
  rcases (norm_nonneg chord).eq_or_lt with zero | pos
  · rw [← zero]; positivity
  · apply (le_of_mul_le_mul_right _ pos)
    nlinarith only [forward, back, schwarz]

theorem same_foot_height {points : Field (Vec 3)} {time label first second : ℝ}
    (left : first ∈ heights) (right : second ∈ heights)
    (unit : ‖sliceNormal points time label‖ = 1)
    (orth : ⟪sliceNormal points time label, points time label⟫_ℝ = 0) :
    |first - second| ≤ 2 * dist (parallelSlice points time label first) (parallelSlice points time label second) := by
  have angle := angles_from_sines ((abs_le.mpr left).trans (by norm_num : (1 / 2 ^ 18 : ℝ) ≤ 1 / 2))
    ((abs_le.mpr right).trans (by norm_num : (1 / 2 ^ 18 : ℝ) ≤ 1 / 2))
  have schwarz := abs_real_inner_le_norm (sliceNormal points time label)
    (parallelSlice points time label first - parallelSlice points time label second)
  simp only [inner_sub_right, parallelSlice, inner_add_right, real_inner_smul_right,
    orth, mul_zero, real_inner_self_eq_norm_sq, unit, one_pow, mul_one, zero_add, one_mul] at schwarz
  exact angle.trans (mul_le_mul_of_nonneg_left schwarz (by norm_num))

end Cartan.FoldedStripSupportMetric
