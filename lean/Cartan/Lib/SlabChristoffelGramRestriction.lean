import Cartan.Lib.BindingMeridianBlockAlgebra

noncomputable section

open Matrix
open scoped InnerProductSpace Matrix.Norms.Frobenius

namespace Cartan.SlabChristoffelGramRestriction

open BindingMeridianBlockAlgebra

abbrev active (index : Fin 3) : Fin 6 := index.castAdd 3

theorem sum_extended (vec : Coords 3) (field : Coords 6) :
    (∑ index, extend vec index * field index) = ∑ index, vec index * field (active index) := by
  simp [extend, Fin.sum_univ_succ, active]

theorem inverse_row_of_dual {metric : SqMat 6} {dual : Coords 3}
    (unit : IsUnit metric.det)
    (pairing : ∀ col, (∑ index, dual index * metric (active index) col) = (Pi.single 2 1 : Coords 6) col) :
    metric⁻¹.row 2 = extend dual := by
  have eqn : extend dual ᵥ* metric = Pi.single 2 1 := by
    funext col
    exact (sum_extended dual (fun row => metric row col)).trans (pairing col)
  have result := congrArg (fun covec => covec ᵥ* metric⁻¹) eqn
  simpa only [Matrix.vecMul_vecMul, metric.mul_nonsing_inv unit, Matrix.vecMul_one,
    Matrix.single_vecMul, one_smul] using result.symm

theorem quadratic_extended (matrix : SqMat 6) (vec : Coords 3) :
    quadratic matrix (extend vec) =
      ∑ row, vec row * ∑ col, vec col * matrix (active row) (active col) := by
  change (∑ row, extend vec row * ∑ col, matrix row col * extend vec col) = _
  rw [sum_extended]
  congr 1
  ext row
  congr 1
  simpa only [mul_comm] using sum_extended vec (matrix (active row))

theorem gram_pair (vec : Coords 3) (clock : Coords 3) (angular : Fin 3 → Vec 3)
    (scalar : ℝ) (direction : Vec 3) :
    (∑ index, vec index * (clock index * scalar + ⟪angular index, direction⟫_ℝ)) =
      (∑ index, vec index * clock index) * scalar + ⟪∑ index, vec index • angular index, direction⟫_ℝ := by
  simp only [Finset.sum_mul, sum_inner, real_inner_smul_left, mul_add, mul_assoc, Finset.sum_add_distrib]

theorem certificate_on_plane {metric : Coords 6 → SqMat 6} {site : Coords 6}
    {clock dual : Coords 3} {angular : Fin 3 → Vec 3} {normal : Vec 3} {speed : ℝ}
    {clockJet : SqMat 3} {angularJet : Fin 3 → Fin 3 → Vec 3}
    (invertible : IsUnit (metric site).det)
    (entries : ∀ row col, metric site (active row) (active col) =
      clock row * clock col + ⟪angular row, angular col⟫_ℝ)
    (orthogonal : ∀ row col : Fin 3, metric site (active row) (col.natAdd 3) = 0)
    (dualClock : ∑ index, dual index * clock index = -speed)
    (dualAngular : ∑ index, dual index • angular index = normal)
    (dualPair : ∀ index, -speed * clock index + ⟪normal, angular index⟫_ℝ =
      if index = 2 then 1 else 0)
    (koszul : ∀ row col lower, coordinateDeriv metric site (active row) (active lower) (active col) +
      coordinateDeriv metric site (active col) (active lower) (active row) -
      coordinateDeriv metric site (active lower) (active row) (active col) =
      2 * (clock lower * clockJet row col + ⟪angular lower, angularJet row col⟫_ℝ))
    (certificate : ∀ vec, |quadratic (Matrix.of fun row col => -christoffel metric site 2 row col) vec| ≤
      12 * quadratic (metric site) vec) (vec : Coords 3) :
    |∑ row, vec row * ∑ col, vec col * (speed * clockJet row col - ⟪normal, angularJet row col⟫_ℝ)| ≤
      12 * ((∑ index, vec index * clock index) ^ 2 + ‖∑ index, vec index • angular index‖ ^ 2) := by
  have pairing (col : Fin 6) : (∑ index, dual index * metric site (active index) col) = (Pi.single 2 1 : Coords 6) col := by
    refine Fin.addCases (m := 3) (n := 3) ?_ ?_ col
    · intro index
      change (∑ row, dual row * metric site (active row) (active index)) = _
      simp only [entries, gram_pair, dualClock, dualAngular, dualPair]
      fin_cases index <;> rfl
    · intro index
      simp only [orthogonal, mul_zero, Finset.sum_const_zero]
      fin_cases index <;> rfl
  have invRow := inverse_row_of_dual invertible pairing
  have gamma (row col : Fin 3) : -christoffel metric site 2 (active row) (active col) =
      speed * clockJet row col - ⟪normal, angularJet row col⟫_ℝ := by
    unfold christoffel
    simp_rw [show ∀ lower, (metric site)⁻¹ 2 lower = extend dual lower from congrFun invRow]
    rw [sum_extended]
    simp_rw [koszul, show ∀ first second : ℝ, first * (2 * second) = 2 * (first * second) by intros; ring]
    rw [← Finset.mul_sum, gram_pair, dualClock, dualAngular]
    ring
  have metricForm : quadratic (metric site) (extend vec) =
      (∑ index, vec index * clock index) ^ 2 + ‖∑ index, vec index • angular index‖ ^ 2 := by
    rw [quadratic_extended]
    simp_rw [entries]
    have flip (row col : Fin 3) : clock row * clock col + ⟪angular row, angular col⟫_ℝ =
        clock col * clock row + ⟪angular col, angular row⟫_ℝ := by rw [mul_comm, real_inner_comm]
    have innerSum (row : Fin 3) : (∑ col, vec col * (clock row * clock col + ⟪angular row, angular col⟫_ℝ)) =
        clock row * (∑ index, vec index * clock index) + ⟪angular row, ∑ index, vec index • angular index⟫_ℝ := by
      calc
        _ = ∑ col, vec col * (clock col * clock row + ⟪angular col, angular row⟫_ℝ) :=
          Finset.sum_congr rfl fun col _ => congrArg (vec col * ·) (flip row col)
        _ = _ := by rw [gram_pair, mul_comm, real_inner_comm]
    simp_rw [innerSum]
    rw [gram_pair, real_inner_self_eq_norm_sq]; ring
  have bound := certificate (extend vec)
  rw [metricForm, quadratic_extended] at bound
  simpa only [Matrix.of_apply, gamma] using bound

end Cartan.SlabChristoffelGramRestriction
