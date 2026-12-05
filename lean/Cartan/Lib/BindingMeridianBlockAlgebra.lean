import Cartan.Defs

noncomputable section

open Matrix

namespace Cartan.BindingMeridianBlockAlgebra

def extend (vec : Coords 3) : Coords 6 := ![vec 0, vec 1, vec 2, 0, 0, 0]

theorem invariant_block {metric : SqMat 6} {block : SqMat 3}
    (entries : ∀ row col : Fin 3, metric (row.castAdd 3) (col.castAdd 3) = block row col)
    (orthogonal : ∀ row col : Fin 3, metric (row.natAdd 3) (col.castAdd 3) = 0)
    (vec : Coords 3) : metric *ᵥ extend vec = extend (block *ᵥ vec) := by
  simp [Fin.forall_fin_succ] at entries orthogonal
  funext row
  fin_cases row <;> simp_all [extend, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem quadratic_three_bound {block : SqMat 3} {bound : ℝ} (positive : 0 ≤ bound)
    (entries : ∀ row col, |block row col| ≤ bound) (vec : Coords 3) :
    quadratic block vec ≤ 3 * bound * (vec 0 ^ 2 + vec 1 ^ 2 + vec 2 ^ 2) := by
  have term (row col : Fin 3) : vec row * (block row col * vec col) ≤
      bound * (vec row ^ 2 + vec col ^ 2) / 2 := by
    calc
      _ ≤ |vec row * (block row col * vec col)| := le_abs_self _
      _ ≤ |vec row| * (bound * |vec col|) := by
        simp only [abs_mul]
        gcongr
        exact entries row col
      _ ≤ _ := by
        have hh := mul_nonneg positive (sq_nonneg (|vec row| - |vec col|))
        ring_nf at hh ⊢
        simp only [sq_abs] at hh
        linarith
  simp only [quadratic, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Finset.univ_eq_empty,
    Finset.sum_empty, add_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, mul_add]
  linarith [term 0 0, term 0 1, term 0 2, term 1 0, term 1 1, term 1 2,
    term 2 0, term 2 1, term 2 2]

theorem inverse_bound {metric : SqMat 6} {block : SqMat 3} {bound : ℝ} (positive : 0 ≤ bound)
    (intertwines : ∀ vec, metric *ᵥ extend vec = extend (block *ᵥ vec))
    (unitBlock : IsUnit block.det) (entries : ∀ row col, |block⁻¹ row col| ≤ bound)
    (vec : Coords 3) : quadratic metric⁻¹ (extend vec) ≤
      3 * bound * (vec 0 ^ 2 + vec 1 ^ 2 + vec 2 ^ 2) := by
  by_cases regular : IsUnit metric.det
  · have eqn := intertwines (block⁻¹ *ᵥ vec)
    rw [Matrix.mulVec_mulVec, block.mul_nonsing_inv unitBlock, Matrix.one_mulVec] at eqn
    have inverseEq := congrArg (fun rhs => metric⁻¹ *ᵥ rhs) eqn
    simp only [Matrix.mulVec_mulVec, metric.nonsing_inv_mul regular, Matrix.one_mulVec] at inverseEq
    rw [quadratic, ← inverseEq]
    convert quadratic_three_bound positive entries vec using 1
    simp [extend, quadratic, dotProduct, Fin.sum_univ_succ]
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ regular]
    simp [quadratic]
    positivity

end Cartan.BindingMeridianBlockAlgebra
