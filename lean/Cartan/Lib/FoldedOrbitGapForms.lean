import Cartan.Lib.FoldedSquareTubeStability

noncomputable section

open Set

namespace Cartan.FoldedOrbitGapForms

open FoldedSquareTube

theorem gap_zero (point : Vec 3) : sliceGap point 0 = point 0 := rfl

theorem gap_one (point : Vec 3) : sliceGap point 1 = point 0 + √3 * point 1 := rfl

theorem gap_two (point : Vec 3) : sliceGap point 2 = point 0 - √3 * point 1 := rfl

theorem gap_add (first second : Vec 3) (index : Fin 3) :
    sliceGap (first + second) index = sliceGap first index + sliceGap second index := by
  fin_cases index <;> simp [sliceGap, gap] <;> ring

theorem gap_smul (scalar : ℝ) (point : Vec 3) (index : Fin 3) :
    sliceGap (scalar • point) index = scalar * sliceGap point index := by
  fin_cases index <;> simp [sliceGap, gap] <;> ring

theorem gap_sub (first second : Vec 3) (index : Fin 3) :
    sliceGap (first - second) index = sliceGap first index - sliceGap second index := by
  fin_cases index <;> simp [sliceGap, gap] <;> ring

theorem gap_continuous (index : Fin 3) : Continuous (fun point : Vec 3 => sliceGap point index) := by
  have proj (axis : Fin 3) := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) axis).continuous
  fin_cases index
  · exact proj 0
  · exact (proj 0).add (continuous_const.mul (proj 1))
  · exact (proj 0).sub (continuous_const.mul (proj 1))

theorem gap_abs_le (point : Vec 3) (index : Fin 3) : |sliceGap point index| ≤ 3 * ‖point‖ := by
  have coord (axis : Fin 3) : |point axis| ≤ ‖point‖ := PiLp.norm_apply_le point axis
  have root : √(3 : ℝ) ≤ 2 := (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
  have term : |√3 * point 1| ≤ 2 * ‖point‖ := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul root (coord 1) (abs_nonneg _) (by norm_num)
  fin_cases index
  · change |point 0| ≤ _; linarith [coord 0, norm_nonneg point]
  · change |point 0 + √3 * point 1| ≤ _; linarith [abs_add_le (point 0) (√3 * point 1), coord 0]
  · change |point 0 - √3 * point 1| ≤ _
    rw [sub_eq_add_neg]; linarith [abs_add_le (point 0) (-(√3 * point 1)), abs_neg (√3 * point 1), coord 0]

theorem source_continuous (index : Fin 3) : Continuous (fun label => sourceGap label index) := by
  fin_cases index
  · exact Real.continuous_cos
  · exact Real.continuous_cos.add (continuous_const.mul Real.continuous_sin)
  · exact Real.continuous_cos.sub (continuous_const.mul Real.continuous_sin)

theorem source_two (label : ℝ) : sourceGap label 2 = 2 * Real.sin (Real.pi / 6 - label) := by
  change Real.cos label - √3 * Real.sin label = _
  rw [Real.sin_sub, Real.cos_pi_div_six, Real.sin_pi_div_six]
  ring

theorem source_wall : sourceGap (Real.pi / 6) 2 = 0 := by simp [source_two]

theorem half_source_bounds {label : ℝ} (mem : label ∈ Ioo 0 (Real.pi / 6)) :
    (1 / 2 : ℝ) ≤ sourceGap label 0 ∧ (1 / 2 : ℝ) ≤ sourceGap label 1 ∧
    Real.pi / 6 - label ≤ sourceGap label 2 := by
  have cosine := Real.cos_le_cos_of_nonneg_of_le_pi mem.1.le (by linarith [Real.pi_pos] : Real.pi / 6 ≤ Real.pi) mem.2.le
  rw [Real.cos_pi_div_six] at cosine
  have root : 1 ≤ √(3 : ℝ) := by norm_num
  have sine := Real.sin_nonneg_of_nonneg_of_le_pi mem.1.le (by linarith [mem.2, Real.pi_pos])
  refine ⟨by change _ ≤ Real.cos label; linarith, ?_, ?_⟩
  · change _ ≤ Real.cos label + √3 * Real.sin label
    linarith [mul_nonneg (Real.sqrt_nonneg 3) sine]
  · rw [source_two]
    have pos := sub_nonneg.mpr mem.2.le
    have bound := Real.mul_le_sin pos (by linarith [mem.1, Real.pi_pos])
    have coef : (1 / 2 : ℝ) ≤ 2 / Real.pi := (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_four])
    linarith [mul_le_mul_of_nonneg_right coef pos]

theorem source_product (label : ℝ) : (∏ index : Fin 3, sourceGap label index) = Real.cos (3 * label) := by
  rw [Fin.prod_univ_three, Real.cos_three_mul]
  change Real.cos label * (Real.cos label + √3 * Real.sin label) *
    (Real.cos label - √3 * Real.sin label) = _
  have root := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  linear_combination -(Real.cos label * Real.sin label ^ 2) * root -
    3 * Real.cos label * (Real.sin_sq_add_cos_sq label)

end Cartan.FoldedOrbitGapForms
