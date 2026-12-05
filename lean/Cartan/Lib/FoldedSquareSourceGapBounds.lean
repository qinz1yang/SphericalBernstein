import Cartan.Lib.FoldedSquareTubeStability

namespace Cartan.FoldedSquareSourceGapBounds

open Set FoldedSquareTube

theorem sliceGap_sub (first second : Vec 3) (index : Fin 3) :
    sliceGap (first - second) index = sliceGap first index - sliceGap second index := by
  fin_cases index
  · rfl
  · change first 0 - second 0 + √3 * (first 1 - second 1) =
      (first 0 + √3 * first 1) - (second 0 + √3 * second 1)
    ring
  · change first 0 - second 0 - √3 * (first 1 - second 1) =
      (first 0 - √3 * first 1) - (second 0 - √3 * second 1)
    ring

theorem abs_sliceGap_le (point : Vec 3) (index : Fin 3) :
    |sliceGap point index| ≤ 3 * ‖point‖ := by
  have firstBound : |point 0| ≤ ‖point‖ := PiLp.norm_apply_le point 0
  have secondBound : |point 1| ≤ ‖point‖ := PiLp.norm_apply_le point 1
  have rootBound : √3 ≤ (2 : ℝ) := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have termBound : |√3 * point 1| ≤ 2 * ‖point‖ := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul rootBound secondBound (abs_nonneg _) (by norm_num)
  fin_cases index
  · change |point 0| ≤ 3 * ‖point‖
    linarith [norm_nonneg point]
  · change |point 0 + √3 * point 1| ≤ 3 * ‖point‖
    linarith [abs_add_le (point 0) (√3 * point 1)]
  · change |point 0 - √3 * point 1| ≤ 3 * ‖point‖
    linarith [abs_sub (point 0) (√3 * point 1)]

theorem sourceGap_left (label : ℝ) :
    sourceGap label 1 = 2 * Real.sin (label + Real.pi / 6) := by
  change Real.cos label + √3 * Real.sin label = _
  rw [Real.sin_add, Real.cos_pi_div_six, Real.sin_pi_div_six]
  ring

theorem sourceGap_right (label : ℝ) :
    sourceGap label 2 = 2 * Real.sin (Real.pi / 6 - label) := by
  change Real.cos label - √3 * Real.sin label = _
  rw [Real.sin_sub, Real.cos_pi_div_six, Real.sin_pi_div_six]
  ring

private theorem distance_le_twice_sin {distance : ℝ} (nonneg : 0 ≤ distance)
    (small : distance ≤ Real.pi / 2) : distance ≤ 2 * Real.sin distance := by
  have coeff : (1 / 2 : ℝ) ≤ 2 / Real.pi := (le_div_iff₀ Real.pi_pos).2 (by linarith [Real.pi_lt_four])
  linarith [mul_le_mul_of_nonneg_right coeff nonneg, Real.mul_le_sin nonneg small]

theorem sourceGap_control {label : ℝ} (inLabels : label ∈ labels) (index : Fin 3) :
    3 / 4 ≤ sourceGap label index ∨
      ∃ wall ∈ labels, sourceGap wall index = 0 ∧ dist label wall ≤ sourceGap label index := by
  obtain ⟨leftBound, rightBound⟩ := inLabels
  have width : 0 ≤ Real.pi / 6 := by positivity
  fin_cases index
  · left
    change 3 / 4 ≤ Real.cos label
    have cosBound := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg label)
      (show Real.pi / 6 ≤ Real.pi by linarith) (abs_le.mpr ⟨leftBound, rightBound⟩)
    rw [Real.cos_abs, Real.cos_pi_div_six] at cosBound
    have rootBound : (3 / 2 : ℝ) ≤ √3 :=
      (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
    linarith
  · right
    refine ⟨-(Real.pi / 6), ⟨le_rfl, by linarith⟩, ?_, ?_⟩
    · simp [sourceGap_left]
    · change dist label (-(Real.pi / 6)) ≤ sourceGap label 1
      rw [sourceGap_left, Real.dist_eq, sub_neg_eq_add, abs_of_nonneg (by linarith)]
      exact distance_le_twice_sin (by linarith) (by linarith)
  · right
    refine ⟨Real.pi / 6, ⟨by linarith, le_rfl⟩, ?_, ?_⟩
    · simp [sourceGap_right]
    · change dist label (Real.pi / 6) ≤ sourceGap label 2
      rw [sourceGap_right, Real.dist_eq, abs_of_nonpos (by linarith), neg_sub]
      exact distance_le_twice_sin (by linarith) (by linarith)

end Cartan.FoldedSquareSourceGapBounds
