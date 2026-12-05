import Cartan.Lib.FoldedSquareTubeStability

namespace Cartan.FoldedOrbitGapProduct

theorem from_product (factors : Fin 3 → ℝ) (positive : ∀ index, 0 ≤ factors index)
    (upper : ∀ index, factors index ≤ 24) (lower : 1 / 32768 ≤ ∏ index, factors index) (index : Fin 3) :
    1 / (32768 * 24 ^ 2 : ℝ) ≤ factors index := by
  rw [Fin.prod_univ_three] at lower
  have pair (first second : Fin 3) : factors first * factors second ≤ 24 * 24 :=
    mul_le_mul (upper _) (upper _) (positive _) (by norm_num)
  have bound (first second third : Fin 3) :
      factors first * (factors second * factors third) ≤ factors first * (24 * 24) :=
    mul_le_mul_of_nonneg_left (pair second third) (positive first)
  fin_cases index
  · change _ ≤ factors 0; linarith only [lower, bound 0 1 2]
  · change _ ≤ factors 1; linarith only [lower, bound 1 0 2]
  · change _ ≤ factors 2; linarith only [lower, bound 2 0 1]

end Cartan.FoldedOrbitGapProduct
