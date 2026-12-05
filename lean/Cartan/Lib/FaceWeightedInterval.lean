import Cartan.Defs

noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace Cartan.FaceWeightedInterval

theorem integral_centered_square {weight field : ℝ → ℝ} (hw : Continuous weight)
    (hf : Continuous field) (left right center : ℝ) :
    (∫ point in left..right, weight point * (field point - center) ^ 2) =
      (∫ point in left..right, weight point * field point ^ 2) -
      2 * center * (∫ point in left..right, weight point * field point) +
      center ^ 2 * (∫ point in left..right, weight point) := by
  have expand (point : ℝ) : weight point * (field point - center) ^ 2 =
      weight point * field point ^ 2 - 2 * center * (weight point * field point) +
      center ^ 2 * weight point := by ring
  simp_rw [expand]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_sub,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] <;>
    apply Continuous.intervalIntegrable <;> fun_prop

theorem integral_square_bound {field : ℝ → ℝ} (hf : Continuous field) {left right : ℝ}
    (ordered : left ≤ right) :
    (∫ point in left..right, field point) ^ 2 ≤
      (right - left) * ∫ point in left..right, field point ^ 2 := by
  obtain rfl | lt := ordered.eq_or_lt
  · simp
  let total := ∫ point in left..right, field point
  let center := total / (right - left)
  have positive := intervalIntegral.integral_nonneg (μ := volume) lt.le (fun point _ => sq_nonneg (field point - center))
  have identity := integral_centered_square (weight := fun _ => 1) continuous_const hf left right center
  simp only [one_mul, intervalIntegral.integral_const, smul_eq_mul, mul_one] at identity
  rw [identity] at positive
  change 0 ≤ (∫ point in left..right, field point ^ 2) - 2 * center * total + center ^ 2 * (right - left) at positive
  change total ^ 2 ≤ _
  dsimp only [center] at positive
  field_simp [sub_ne_zero.mpr lt.ne'] at positive
  nlinarith [mul_nonneg (sub_nonneg.mpr lt.le) (sq_nonneg total)]

private theorem anchored_segment {weight field : ℝ → ℝ} (hw : Continuous weight)
    (nonneg : ∀ point ∈ Icc 0 1, 0 ≤ weight point) (hf : ContDiff ℝ 1 field)
    {left right anchor : ℝ} (start : 0 ≤ left) (ordered : left ≤ right) (stop : right ≤ 1)
    (ha : 0 ≤ anchor) (bound : ∀ point ∈ Icc left right, anchor ≤ weight point) :
    anchor * (field right - field left) ^ 2 ≤
      (right - left) * ∫ point in (0 : ℝ)..1, weight point * deriv field point ^ 2 := by
  have hd := hf.continuous_deriv (by norm_num)
  have changeVal := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := left) (b := right)
    (fun point _ => (hf.differentiable (by norm_num) point).hasDerivAt) (hd.intervalIntegrable ..)
  have basic := integral_square_bound hd ordered
  rw [changeVal] at basic
  have integral_bound : anchor * (∫ point in left..right, deriv field point ^ 2) ≤
      ∫ point in left..right, weight point * deriv field point ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on ordered
    · exact (continuous_const.mul (hd.pow 2)).intervalIntegrable ..
    · exact (hw.mul (hd.pow 2)).intervalIntegrable ..
    · exact fun point inside => mul_le_mul_of_nonneg_right (bound point inside) (sq_nonneg _)
  have inclusion := intervalIntegral.integral_mono_interval start ordered stop
    (f := fun point => weight point * deriv field point ^ 2) (μ := volume)
    ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun point inside =>
      mul_nonneg (nonneg point ⟨inside.1.le, inside.2⟩) (sq_nonneg _)))
    ((hw.mul (hd.pow 2)).intervalIntegrable ..)
  calc
    _ ≤ anchor * ((right - left) * ∫ point in left..right, deriv field point ^ 2) :=
      mul_le_mul_of_nonneg_left basic ha
    _ = (right - left) * (anchor * ∫ point in left..right, deriv field point ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (integral_bound.trans inclusion) (sub_nonneg.mpr ordered)

theorem monotone_weight_anchor {weight field : ℝ → ℝ} (hw : Continuous weight)
    (nonneg : ∀ point ∈ Icc 0 1, 0 ≤ weight point) (mono : MonotoneOn weight (Icc 0 1))
    (hf : ContDiff ℝ 1 field) :
    (∫ point in (0 : ℝ)..1, weight point * (field point - field 1) ^ 2) ≤
      (∫ point in (0 : ℝ)..1, weight point * deriv field point ^ 2) / 2 := by
  let energy := ∫ point in (0 : ℝ)..1, weight point * deriv field point ^ 2
  have pointwise (point : ℝ) (inside : point ∈ Icc 0 1) :
      weight point * (field point - field 1) ^ 2 ≤ (1 - point) * energy := by
    rw [sub_sq_comm (field point)]
    exact anchored_segment hw nonneg hf inside.1 inside.2 le_rfl (nonneg point inside)
      fun arg harg => mono inside ⟨inside.1.trans harg.1, harg.2⟩ harg.1
  have estimate := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    ((hw.mul ((hf.continuous.sub continuous_const).pow 2)).intervalIntegrable ..)
    (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable ..) pointwise
  change (∫ point in (0 : ℝ)..1, weight point * (field point - field 1) ^ 2) ≤
    ∫ point in (0 : ℝ)..1, (1 - point) * energy at estimate
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub (f := fun _ : ℝ => (1 : ℝ))
    (g := fun point : ℝ => point)
    (continuous_const.intervalIntegrable ..) (continuous_id.intervalIntegrable ..)] at estimate
  norm_num [id_def] at estimate
  linarith

theorem antitone_weight_anchor {weight field : ℝ → ℝ} (hw : Continuous weight)
    (nonneg : ∀ point ∈ Icc 0 1, 0 ≤ weight point) (anti : AntitoneOn weight (Icc 0 1))
    (hf : ContDiff ℝ 1 field) :
    (∫ point in (0 : ℝ)..1, weight point * (field point - field 0) ^ 2) ≤
      (∫ point in (0 : ℝ)..1, weight point * deriv field point ^ 2) / 2 := by
  let energy := ∫ point in (0 : ℝ)..1, weight point * deriv field point ^ 2
  have pointwise (point : ℝ) (inside : point ∈ Icc 0 1) :
      weight point * (field point - field 0) ^ 2 ≤ point * energy := by
    simpa only [sub_zero] using anchored_segment hw nonneg hf (left := 0) (right := point)
      le_rfl inside.1 inside.2 (nonneg point inside) (fun arg harg =>
        anti ⟨harg.1, harg.2.trans inside.2⟩ inside harg.2)
  have estimate := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    ((hw.mul ((hf.continuous.sub continuous_const).pow 2)).intervalIntegrable ..)
    ((continuous_id.mul continuous_const).intervalIntegrable ..) pointwise
  change (∫ point in (0 : ℝ)..1, weight point * (field point - field 0) ^ 2) ≤
    ∫ point in (0 : ℝ)..1, point * energy at estimate
  rw [intervalIntegral.integral_mul_const] at estimate
  norm_num at estimate
  linarith

end Cartan.FaceWeightedInterval
