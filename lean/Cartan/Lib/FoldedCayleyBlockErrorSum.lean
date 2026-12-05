import Cartan.Lib.FoldedCayleyRelativeGaps
import Cartan.Lib.FoldedCayleyHeightBlockReadout
import Cartan.Lib.FoldedCayleyMeridianComparison

noncomputable section

namespace Cartan.FoldedCayleyBlockErrorSum

open FoldedCayleyOrbitPair FoldedCayleyHeightBlockReadout FoldedCayleyCompactMeridian FoldedInvariantTubeJetMetric

theorem combine {base actual scale : ℝ} {terms next costs : Fin 3 → ℝ} (error : ℝ)
    (main : |base - actual| ≤ error * scale) (rest : ∀ idx, |terms idx - next idx| ≤ error * costs idx) :
    |(base + ∑ idx, terms idx) - (actual + ∑ idx, next idx)| ≤ error * (scale + ∑ idx, costs idx) := by
  have triangle : |∑ idx : Fin 3, (terms idx - next idx)| ≤ ∑ idx, |terms idx - next idx| := Finset.abs_sum_le_sum_abs ..
  rw [show (base + ∑ idx, terms idx) - (actual + ∑ idx, next idx) = (base - actual) + ∑ idx, (terms idx - next idx) by rw [Finset.sum_sub_distrib]; ring,mul_add,Finset.mul_sum]
  exact (abs_add_le ..).trans (add_le_add main (triangle.trans (Finset.sum_le_sum fun idx _ => rest idx)))

theorem scale_error {first second cost error : ℝ} (bound : |first - second| ≤ error * cost) (coeff weight : ℝ) :
    |coeff^2 * first * weight^2 - coeff^2 * second * weight^2| ≤ error * (coeff^2 * cost * weight^2) := by
  rw [show coeff^2 * first * weight^2 - coeff^2 * second * weight^2 = coeff^2 * (first - second) * weight^2 by ring,abs_mul,abs_mul,
    abs_of_nonneg (sq_nonneg coeff),abs_of_nonneg (sq_nonneg weight)]
  calc coeff^2 * |first - second| * weight^2 ≤ coeff^2 * (error * cost) * weight^2 :=
         mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bound (sq_nonneg _)) (sq_nonneg _)
       _ = _ := by ring

end Cartan.FoldedCayleyBlockErrorSum
