import Cartan.Lib.FoldedContactJetIntegration

noncomputable section

open Set Metric

namespace Cartan.FoldedContactCoefficientComparison

open FoldedChamberHessianFiber

def form (fiber : Fiber) (shift value : ℝ) (direction : Vec 2) :=
  let ratio := Real.sqrt (1 + fiber.speed ^ 2)
  let mean := -(∑ index, fiber.curv index)
  ‖direction‖ ^ 2 / ratio ^ 2 + 2 * mean * fiber.speed * value * direction 1 / ratio +
    2 * fiber.speed * fiber.gradient * value * direction 0 / ratio ^ 2 +
    (mean ^ 2 - (∑ index, fiber.curv index ^ 2) - 4) * value ^ 2 + shift * (value ^ 2 + ‖direction‖ ^ 2)

theorem form_smul (fiber : Fiber) (shift scale value : ℝ) (direction : Vec 2) :
    form fiber shift (scale * value) (scale • direction) = scale ^ 2 * form fiber shift value direction := by
  simp only [form, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, PiLp.smul_apply, smul_eq_mul]
  ring

abbrev Sample := ℝ × (Fin 4 → ℝ) × ℝ × ℝ × ℝ × Vec 2

def evaluate (shift : ℝ) (arg : Sample) := arg.1 * form ⟨arg.2.1,arg.2.2.1,arg.2.2.2.1⟩ shift arg.2.2.2.2.1 arg.2.2.2.2.2

private theorem evaluate_continuous (shift : ℝ) : Continuous (evaluate shift) := by
  apply continuous_iff_continuousAt.mpr
  intro site
  have pos : 0 < Real.sqrt (1 + site.2.2.1 ^ 2) := Real.sqrt_pos.mpr (by positivity)
  unfold evaluate form
  fun_prop (disch := first | exact pos.ne' | exact pow_ne_zero 2 pos.ne' | positivity)

private theorem threshold (shift : ℝ) : ∃ tolerance : ℝ, 0 < tolerance ∧
    ∀ before after : Sample, ‖before‖ ≤ 5 → dist after before ≤ tolerance →
      |evaluate shift after - evaluate shift before| ≤ 1 / 65536 := by
  have uc := (isCompact_closedBall (0 : Sample) 6).uniformContinuousOn_of_continuous (evaluate_continuous shift).continuousOn
  obtain ⟨delta, hd, uniform⟩ := Metric.uniformContinuousOn_iff_le.mp uc (1 / 65536) (by norm_num)
  refine ⟨min delta 1, lt_min hd zero_lt_one, ?_⟩
  intro before after small close
  have inside : before ∈ closedBall (0 : Sample) 6 := by rw [mem_closedBall, dist_zero_right]; linarith
  have nearby : after ∈ closedBall (0 : Sample) 6 := by
    rw [mem_closedBall]
    calc dist after 0 ≤ dist after before + dist before 0 := dist_triangle ..
      _ ≤ 1 + 5 := add_le_add (close.trans (min_le_right ..)) (by simpa using small)
      _ = 6 := by norm_num
  exact uniform after nearby before inside (close.trans (min_le_left ..))

theorem relative_threshold (shift : ℝ) : ∃ tolerance : ℝ, 0 < tolerance ∧
    ∀ (before after : Fiber) (mass value : ℝ) (direction next : Vec 2),
      (∀ index, |before.curv index| ≤ 5) → |before.speed| ≤ 5 → |before.gradient| ≤ 5 →
      (∀ index, |after.curv index - before.curv index| ≤ tolerance) →
      |after.speed - before.speed| ≤ tolerance → |after.gradient - before.gradient| ≤ tolerance →
      |mass - 1| ≤ tolerance → ‖next - direction‖ ≤ tolerance * ‖direction‖ →
      |mass * form after shift value next - form before shift value direction| ≤
        (value ^ 2 + ‖direction‖ ^ 2) / 65536 := by
  obtain ⟨tolerance, ht, estimate⟩ := threshold shift
  refine ⟨tolerance, ht, ?_⟩
  intro before after mass value direction next curv speed gradient changeC changeS changeG changeM changeD
  let size := Real.sqrt (value ^ 2 + ‖direction‖ ^ 2)
  have sizeSq : size ^ 2 = value ^ 2 + ‖direction‖ ^ 2 := Real.sq_sqrt (by positivity)
  have sizeN : 0 ≤ size := Real.sqrt_nonneg _
  by_cases zero : size = 0
  · rw [zero, zero_pow (by decide : 2 ≠ 0)] at sizeSq
    have vZero : value = 0 := by nlinarith only [sizeSq, sq_nonneg value, sq_nonneg ‖direction‖]
    have dZero : direction = 0 := norm_eq_zero.mp (by nlinarith only [sizeSq, sq_nonneg value, sq_nonneg ‖direction‖])
    rw [dZero, sub_zero, norm_zero, mul_zero] at changeD
    simp [vZero, dZero, norm_le_zero_iff.mp changeD, form]
  have pos : 0 < size := lt_of_le_of_ne sizeN (Ne.symm zero)
  let inv := size⁻¹
  have invN : 0 ≤ inv := inv_nonneg.mpr sizeN
  have invSize : inv * size = 1 := inv_mul_cancel₀ zero
  have leftBound : |value| ≤ size := (sq_le_sq₀ (abs_nonneg _) sizeN).mp (by rw [sq_abs, sizeSq]; linarith [sq_nonneg ‖direction‖])
  have rightBound : ‖direction‖ ≤ size := (sq_le_sq₀ (norm_nonneg _) sizeN).mp (by rw [sizeSq]; linarith [sq_nonneg value])
  let first : Sample := (1,before.curv,before.speed,before.gradient,inv * value,inv • direction)
  let second : Sample := (mass,after.curv,after.speed,after.gradient,inv * value,inv • next)
  have leftUnit : ‖inv * value‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg invN, ← invSize]
    exact mul_le_mul_of_nonneg_left leftBound invN
  have rightUnit : ‖inv • direction‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg invN, ← invSize]
    exact mul_le_mul_of_nonneg_left rightBound invN
  have firstBound : ‖first‖ ≤ 5 := by
    simp only [first, Prod.norm_def, max_le_iff]
    exact ⟨by norm_num, (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 5)).mpr curv, speed, gradient,
      leftUnit.trans (by norm_num), rightUnit.trans (by norm_num)⟩
  have slopeDiff : dist (inv • next) (inv • direction) ≤ tolerance := by
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg invN]
    calc inv * ‖next - direction‖ ≤ inv * (tolerance * ‖direction‖) := mul_le_mul_of_nonneg_left changeD invN
      _ ≤ inv * (tolerance * size) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left rightBound ht.le) invN
      _ = tolerance := by rw [mul_left_comm, invSize, mul_one]
  have distBound : dist second first ≤ tolerance := by
    simp only [second, first, Prod.dist_eq, max_le_iff]
    exact ⟨changeM, (dist_pi_le_iff ht.le).mpr changeC, changeS, changeG, (dist_self _).trans_le ht.le, slopeDiff⟩
  have h := estimate first second firstBound distBound
  change |mass * form after shift (inv * value) (inv • next) - 1 * form before shift (inv * value) (inv • direction)| ≤ _ at h
  rw [form_smul, form_smul, one_mul, mul_left_comm, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg inv)] at h
  have invSq : size ^ 2 * inv ^ 2 = 1 := by rw [← mul_pow, mul_comm, invSize, one_pow]
  calc |mass * form after shift value next - form before shift value direction| =
        size ^ 2 * (inv ^ 2 * |mass * form after shift value next - form before shift value direction|) := by rw [← mul_assoc, invSq, one_mul]
    _ ≤ size ^ 2 * (1 / 65536) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = _ := by rw [sizeSq]; ring

end Cartan.FoldedContactCoefficientComparison
