import Cartan.Lib.FoldedTubeDualCoordinate

noncomputable section

open Matrix
open scoped InnerProductSpace

namespace Cartan.FoldedTubeMetricRank

open BindingCayleyColumns FoldedTubeDualCoordinate

set_option backward.isDefEq.respectTransparency false

theorem quadratic_tubeMetric (points : Field (Vec 3)) (param : ℝ) (coord test : Coords 6) :
    quadratic (tubeMetric points param coord) test =
      ‖∑ index, test index • coordinateDeriv (tubeChart points) coord index‖ ^ 2 +
        ((timeRate param (coord 0))⁻¹ * test 0) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  simp [quadratic, tubeMetric, mulVec, dotProduct, mul_add, Finset.mul_sum,
    Finset.sum_add_distrib, mul_ite, ite_and, pow_two, mul_comm, mul_left_comm, real_inner_comm]

private def orbitColumns (point : Vec 3) : Fin 3 → Vec 6 :=
  ![!₂[0, 0, 4 * sliceGap point 0, 0, 0, 0], !₂[0, 0, 0, -2 * sliceGap point 1, 0, 0],
    !₂[0, 0, 0, 0, -2 * sliceGap point 2, 0]]

private theorem orbitColumns_eq (point : Vec 3) (index : Fin 3) :
    observe (rotatedTangent (generator index) (diagonalOf point), 0) = orbitColumns point index := by
  have root : √(6 : ℝ) = √2 * √3 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
  ext slot
  fin_cases index <;> fin_cases slot <;>
    simp [orbitColumns, observe, rotatedTangent, generator, skewOf, diagonalOf, frameMatrix,
      Matrix.vecHead, Matrix.vecTail, Matrix.transpose_apply, Function.update, Fin.natAdd, sliceGap, gap, root] <;>
    ring_nf <;> norm_num <;> ring

private theorem vanishing_columns {tangent ray : Vec 3} {point : Vec 3}
    (gaps : ∀ index, 0 < sliceGap point index) (independent : ∀ first second : ℝ,
      first • tangent + second • ray = 0 → first = 0 ∧ second = 0)
    {test : Coords 6} (timeZero : test 0 = 0)
    (zeroSum : test 1 • insertMeridian tangent + (test 2 • insertMeridian ray +
      (test 3 • orbitColumns point 0 + (test 4 • orbitColumns point 1 + test 5 • orbitColumns point 2))) = 0) :
    test = 0 := by
  have coordinates (slot : Fin 6) := congrArg (fun vec : Vec 6 => vec slot) zeroSum
  have firstOrbit := coordinates 2
  have secondOrbit := coordinates 3
  have thirdOrbit := coordinates 4
  simp [insertMeridian, orbitColumns, smul_eq_mul] at firstOrbit secondOrbit thirdOrbit
  have thirdZero : test 3 = 0 := by rcases firstOrbit with h | h <;> first | exact h | linarith [gaps 0]
  have fourthZero : test 4 = 0 := by rcases secondOrbit with h | h <;> first | exact h | linarith [gaps 1]
  have fifthZero : test 5 = 0 := by rcases thirdOrbit with h | h <;> first | exact h | linarith [gaps 2]
  have meridian : test 1 • tangent + test 2 • ray = 0 := by
    ext slot
    fin_cases slot
    · simpa [insertMeridian, orbitColumns] using coordinates 0
    · simpa [insertMeridian, orbitColumns] using coordinates 1
    · simpa [insertMeridian, orbitColumns] using coordinates 5
  obtain ⟨angleZero, heightZero⟩ := independent _ _ meridian
  funext index
  fin_cases index <;> assumption

theorem posDef {points : Field (Vec 3)} {param time label height : ℝ}
    (rate : 0 < timeRate param time)
    (regular : DifferentiableAt ℝ (fun arg => parallelSlice points time arg height) label)
    (independent : ∀ first second : ℝ, first • deriv (fun arg => parallelSlice points time arg height) label +
      second • heightVelocity points time label height = 0 → first = 0 ∧ second = 0)
    (gaps : ∀ index, 0 < sliceGap (parallelSlice points time label height) index) :
    (tubeMetric points param (center time label height)).PosDef := by
  let coord := center time label height
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext row col
    simp [tubeMetric, Matrix.conjTranspose_apply, real_inner_comm, and_comm]
  intro test nonzero
  simp only [star_trivial]
  change 0 < quadratic (tubeMetric points param coord) test
  rw [quadratic_tubeMetric]
  let total := ∑ index, test index • coordinateDeriv (tubeChart points) coord index
  change 0 < ‖total‖ ^ 2 + ((timeRate param time)⁻¹ * test 0) ^ 2
  by_contra! nonpos
  have collapsed : total = 0 := by
    apply norm_eq_zero.mp
    nlinarith only [nonpos, sq_nonneg ((timeRate param time)⁻¹ * test 0), norm_nonneg total]
  have timeZero : test 0 = 0 := by
    have productZero : (timeRate param time)⁻¹ * test 0 = 0 := by
      nlinarith only [nonpos, sq_nonneg ‖total‖, sq_nonneg ((timeRate param time)⁻¹ * test 0)]
    exact (mul_eq_zero.mp productZero).resolve_left (inv_ne_zero rate.ne')
  apply nonzero
  apply vanishing_columns gaps independent timeZero
  have orbit (index : Fin 3) := (orbit_velocity points time label height index).trans (orbitColumns_eq _ _)
  have third : coordinateDeriv (tubeChart points) coord 3 = orbitColumns _ 0 := orbit 0
  have fourth : coordinateDeriv (tubeChart points) coord 4 = orbitColumns _ 1 := orbit 1
  have fifth : coordinateDeriv (tubeChart points) coord 5 = orbitColumns _ 2 := orbit 2
  have expanded : total = test 0 • coordinateDeriv (tubeChart points) coord 0 +
      (test 1 • coordinateDeriv (tubeChart points) coord 1 +
      (test 2 • coordinateDeriv (tubeChart points) coord 2 +
      (test 3 • coordinateDeriv (tubeChart points) coord 3 +
      (test 4 • coordinateDeriv (tubeChart points) coord 4 + test 5 • coordinateDeriv (tubeChart points) coord 5)))) := by
    simp [total, Fin.sum_univ_succ]
  rw [expanded, timeZero, zero_smul, zero_add, third, fourth, fifth] at collapsed
  simpa only [coord, label_column regular, height_column] using collapsed

end Cartan.FoldedTubeMetricRank
