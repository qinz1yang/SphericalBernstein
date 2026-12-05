import Cartan.Lib.BindingCayleyColumns

noncomputable section

open Matrix
open scoped InnerProductSpace

namespace Cartan.FoldedTubeCayleyGapColumns

open BindingCayleyColumns

def orbitColumns (point : Vec 3) : Fin 3 → Vec 6 :=
  ![!₂[0, 0, 4 * sliceGap point 0, 0, 0, 0],
    !₂[0, 0, 0, -2 * sliceGap point 1, 0, 0],
    !₂[0, 0, 0, 0, -2 * sliceGap point 2, 0]]

set_option maxHeartbeats 800000 in
theorem orbit_velocity_eq (points : Field (Vec 3)) (time label height : ℝ) (index : Fin 3) :
    coordinateDeriv (tubeChart points) (center time label height) (index.natAdd 3) =
      orbitColumns (parallelSlice points time label height) index := by
  rw [orbit_velocity]
  generalize parallelSlice points time label height = point
  have root : √(6 : ℝ) = √2 * √3 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  ext slot
  fin_cases index <;> fin_cases slot <;>
    simp [orbitColumns, observe, rotatedTangent, generator, skewOf, diagonalOf, frameMatrix,
      Matrix.vecMul, Matrix.vecHead, Matrix.vecTail, dotProduct, Fin.sum_univ_succ,
      Function.update, Fin.natAdd, sliceGap, gap, root] <;> ring_nf <;> norm_num <;> ring

theorem kernel_of_columns {columns : Fin 6 → Vec 6} {point along vertical : Vec 3}
    (labelCol : columns 1 = insertMeridian along) (heightCol : columns 2 = insertMeridian vertical)
    (orbit : ∀ index : Fin 3, columns (index.natAdd 3) = orbitColumns point index)
    (gaps : ∀ index, sliceGap point index ≠ 0)
    (independent : ∀ first second : ℝ, first • along + second • vertical = 0 → first = 0 ∧ second = 0)
    (weights : Coords 6) (timeZero : weights 0 = 0) (total : (∑ index, weights index • columns index) = 0) :
    weights = 0 := by
  have orbitThree : columns 3 = orbitColumns point 0 := orbit 0
  have orbitFour : columns 4 = orbitColumns point 1 := orbit 1
  have orbitFive : columns 5 = orbitColumns point 2 := orbit 2
  have reduced : weights 1 • insertMeridian along + (weights 2 • insertMeridian vertical +
      (weights 3 • orbitColumns point 0 + (weights 4 • orbitColumns point 1 + weights 5 • orbitColumns point 2))) = 0 := by
    simpa [Fin.sum_univ_succ, timeZero, labelCol, heightCol, orbitThree, orbitFour, orbitFive] using total
  have third : weights 3 = 0 := by
    have eqn := congrArg (fun vec : Vec 6 => vec 2) reduced
    simpa [insertMeridian, orbitColumns, gaps, mul_eq_zero] using eqn
  have fourth : weights 4 = 0 := by
    have eqn := congrArg (fun vec : Vec 6 => vec 3) reduced
    simpa [insertMeridian, orbitColumns, gaps, mul_eq_zero] using eqn
  have fifth : weights 5 = 0 := by
    have eqn := congrArg (fun vec : Vec 6 => vec 4) reduced
    simpa [insertMeridian, orbitColumns, gaps, mul_eq_zero] using eqn
  simp only [third, fourth, fifth, zero_smul, add_zero, ← map_smul, ← map_add] at reduced
  have innerZero := congrArg (fun vec : Vec 6 => ⟪vec, insertMeridian (weights 1 • along + weights 2 • vertical)⟫_ℝ) reduced
  rw [inner_zero_left, inner_insert] at innerZero
  obtain ⟨first, second⟩ := independent _ _ (inner_self_eq_zero.mp innerZero)
  funext index
  fin_cases index <;> assumption

end Cartan.FoldedTubeCayleyGapColumns
