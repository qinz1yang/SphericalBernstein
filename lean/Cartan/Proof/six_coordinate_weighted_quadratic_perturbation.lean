import Cartan.Spec.six_coordinate_weighted_quadratic_perturbation

namespace Cartan.Proof

private theorem weightedQuadraticDifference {tolerance : ℝ} (nonneg : 0 ≤ tolerance)
    {scale : Coords 6} {before after : SqMat 6}
    (entries : ∀ row col, |before row col - after row col| ≤ tolerance * |scale row * scale col|)
    (weights : Coords 6) :
    |quadratic before weights - quadratic after weights| ≤
      6 * tolerance * ∑ index, (scale index * weights index) ^ 2 := by
  let summand (row col : Fin 6) := weights row * ((before row col - after row col) * weights col)
  let magnitude (index : Fin 6) := |scale index * weights index|
  have expansion : quadratic before weights - quadratic after weights =
      ∑ row, ∑ col, summand row col := by
    unfold quadratic
    rw [← dotProduct_sub, ← Matrix.sub_mulVec]
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Finset.mul_sum, summand]
  have term (row col : Fin 6) : |summand row col| ≤ tolerance * magnitude row * magnitude col := by
    calc
      |summand row col| = |weights row| * (|before row col - after row col| * |weights col|) := by
        simp only [summand, abs_mul]
      _ ≤ |weights row| * ((tolerance * |scale row * scale col|) * |weights col|) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (entries row col) (abs_nonneg _))
          (abs_nonneg _)
      _ = _ := by simp only [magnitude, abs_mul]; ring
  calc
    _ = |∑ row, ∑ col, summand row col| := congrArg abs expansion
    _ ≤ ∑ row, |∑ col, summand row col| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ row, ∑ col, tolerance * magnitude row * magnitude col := by
      refine Finset.sum_le_sum (fun row _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_)
      exact Finset.sum_le_sum (fun col _ => term row col)
    _ = tolerance * (∑ index, magnitude index) ^ 2 := by
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul, ← Finset.mul_sum, sq, mul_assoc]
    _ ≤ tolerance * (6 * ∑ index, (scale index * weights index) ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ nonneg
      simpa [magnitude, mul_pow, sq_abs] using
        (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 6))) (f := magnitude))
    _ = _ := by ring

theorem six_coordinate_weighted_quadratic_perturbation :
    Cartan.Spec.six_coordinate_weighted_quadratic_perturbation := by
  intro lower error lowerPos errorPos
  let tolerance := min (lower / 12) (error * lower / 12)
  have tolerancePos : 0 < tolerance := lt_min (by positivity) (by positivity)
  refine ⟨tolerance, tolerancePos, ?_⟩
  intro scale fitted prepared before after fittedLower metricEntries testEntries weights
  let energy := ∑ index, (scale index * weights index) ^ 2
  have energyNonneg : 0 ≤ energy := Finset.sum_nonneg (fun index _ => sq_nonneg _)
  have metricLimit : tolerance ≤ lower / 12 := min_le_left _ _
  have testLimit : tolerance ≤ error * lower / 12 := min_le_right _ _
  have metricFactor : 6 * tolerance ≤ lower / 2 := by linarith only [metricLimit]
  have testFactor : 6 * tolerance ≤ error * lower / 2 := by linarith only [testLimit]
  have metricError : quadratic fitted weights - quadratic prepared weights ≤ 6 * tolerance * energy :=
    (le_abs_self _).trans (weightedQuadraticDifference tolerancePos.le metricEntries weights)
  have fittedBound : lower * energy ≤ quadratic fitted weights := fittedLower weights
  have preparedBound : lower / 2 * energy ≤ quadratic prepared weights := by
    linarith only [fittedBound, metricError, mul_le_mul_of_nonneg_right metricFactor energyNonneg]
  calc
    _ ≤ 6 * tolerance * energy := weightedQuadraticDifference tolerancePos.le testEntries weights
    _ ≤ (error * lower / 2) * energy := mul_le_mul_of_nonneg_right testFactor energyNonneg
    _ = error * (lower / 2 * energy) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left preparedBound errorPos.le

end Cartan.Proof
