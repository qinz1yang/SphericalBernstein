import Mathlib

noncomputable section

namespace Cartan.FoldedContactBlockBudget

open Set

abbrev heightGate : ℝ := 1 / 2 ^ 23
abbrev slopeGate : ℝ := 1 / 120000

def minStretch (shape : ℝ) := 1 - heightGate ^ 2 / 2 - shape * heightGate

theorem stretch_bounds {shape angle curvature : ℝ} (ha : |angle| ≤ heightGate)
    (hk : |curvature| ≤ shape) : minStretch shape ≤ Real.cos angle - curvature * Real.sin angle ∧
      Real.cos angle - curvature * Real.sin angle ≤ 1 + shape * heightGate := by
  have hs : |Real.sin angle| ≤ heightGate := Real.abs_sin_le_abs.trans ha
  have prod : |curvature * Real.sin angle| ≤ shape * heightGate := by
    rw [abs_mul]
    exact mul_le_mul hk hs (abs_nonneg _) ((abs_nonneg _).trans hk)
  have sqBound := mul_self_le_mul_self (abs_nonneg angle) ha
  rw [← sq, sq_abs, ← sq] at sqBound
  constructor
  · unfold minStretch
    exact sub_le_sub ((sub_le_sub_left (div_le_div_of_nonneg_right sqBound (by norm_num : (0 : ℝ) ≤ 2)) 1).trans
      Real.one_sub_sq_div_two_le_cos) (abs_le.mp prod).2
  · linarith only [Real.cos_le_one angle, (abs_le.mp prod).1]

def blockBounds (shape gradient speed : ℝ) : Fin 4 → ℝ :=
  let inv := (minStretch shape)⁻¹
  let ratio := (shape + heightGate) * inv
  let ratios := (shape + 2 * heightGate) * inv
  let vol := (1 + shape * heightGate) ^ 4
  let map₀ := max inv speed + gradient * heightGate * inv
  let map₁ := inv * ratio + gradient * inv ^ 2
  let map₂ := inv * (1 + 2 * ratio ^ 2) + 2 * gradient * ratio * inv ^ 2
  let map₃ := inv * (5 * ratio + 6 * ratio ^ 3) + gradient * (2 + 6 * ratio ^ 2) * inv ^ 2
  let vol₁ := 2 * ratios
  let vol₂ := 4 + 3 * ratios ^ 2
  let vol₃ := 20 * ratios + 3 * ratios ^ 3
  let vel := slopeGate * map₁
  let accel := slopeGate * map₂
  let jerk := slopeGate * map₃
  ![vol * (vol₃ * (1 + map₀ * slopeGate) + 3 * vol₂ * vel + 3 * vol₁ * (vel ^ 2 + accel) +
      3 * vel ^ 3 + 3 * vel * accel + jerk),
    vol * (vol₂ * map₀ + 2 * vol₁ * (vel * map₀ + map₁) + (3 * vel ^ 2 + accel) * map₀ +
      2 * vel * map₁ + map₂),
    vol * (vol₁ * map₀ ^ 2 + 3 * vel * map₀ ^ 2 + 2 * map₁ * map₀), vol * (3 * map₀ ^ 3)]

theorem block_bounds_with_slack (index : Fin 4) :
    blockBounds (5001 / 1000) (2001 / 1000) (1301 / 1000) index <
      ![(476 : ℝ), 314, 36, 7] index := by
  fin_cases index <;> norm_num [blockBounds, minStretch, heightGate, slopeGate, max_def]

theorem row_sum_bound (value covector : ℝ) :
    (476 * heightGate + 314 * slopeGate) * value ^ 2 +
      2 * (314 * heightGate + 36 * slopeGate) * |value| * |covector| +
      (36 * heightGate + 7 * slopeGate) * covector ^ 2 ≤
      (790 * heightGate + 350 * slopeGate) * (value ^ 2 + covector ^ 2) := by
  have cross := sq_nonneg (|value| - |covector|)
  rw [sub_sq, sq_abs, sq_abs] at cross
  norm_num [heightGate, slopeGate] at *
  linarith only [cross, sq_nonneg covector]

theorem scaled_hessian_change {hessian rate : ℝ → ℝ} (value covector : ℝ)
    (diff : ∀ scale ∈ Icc (0 : ℝ) 1, HasDerivWithinAt hessian (rate scale) (Icc 0 1) scale)
    (blocks : ∀ scale ∈ Ico (0 : ℝ) 1, |rate scale| ≤
      (476 * heightGate + 314 * slopeGate) * value ^ 2 +
      2 * (314 * heightGate + 36 * slopeGate) * |value| * |covector| +
      (36 * heightGate + 7 * slopeGate) * covector ^ 2) {scale : ℝ} (hs : scale ∈ Icc (0 : ℝ) 1) :
    |hessian scale - hessian 0| ≤ scale * (790 * heightGate + 350 * slopeGate) * (value ^ 2 + covector ^ 2) := by
  have bound := norm_image_sub_le_of_norm_deriv_le_segment' diff
    (fun time ht => (blocks time ht).trans (row_sum_bound value covector)) scale hs
  simpa only [Real.norm_eq_abs, sub_zero, mul_assoc, mul_left_comm, mul_comm] using bound

end Cartan.FoldedContactBlockBudget
