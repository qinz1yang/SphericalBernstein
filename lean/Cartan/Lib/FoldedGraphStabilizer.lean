import Cartan.Lib.FoldedGraphDiagonal

noncomputable section

open Matrix
open scoped Matrix.Norms.Frobenius

namespace Cartan.FoldedGraphStabilizer

open FoldedGraphDiagonal

theorem transport_simple_diagonal (first second : Rotation) {values : Fin 3 → ℝ}
    (simple : Function.Injective values)
    (equal : first.val * diagonal values * first.valᵀ = second.val * diagonal values * second.valᵀ)
    (target : Fin 3 → ℝ) :
    first.val * diagonal target * first.valᵀ = second.val * diagonal target * second.valᵀ := by
  have orth (rotation : Rotation) := (mem_orthogonalGroup_iff _ _).mp
    (mem_specialOrthogonalGroup_iff.mp rotation.property).1
  have orth' (rotation : Rotation) := (mem_orthogonalGroup_iff' _ _).mp
    (mem_specialOrthogonalGroup_iff.mp rotation.property).1
  let changeBasis := second.valᵀ * first.val
  have commutes : changeBasis * diagonal values = diagonal values * changeBasis := calc
    _ = second.valᵀ * (first.val * diagonal values * first.valᵀ) * first.val := by
      simp only [changeBasis, Matrix.mul_assoc, orth', Matrix.mul_one]
    _ = second.valᵀ * (second.val * diagonal values * second.valᵀ) * first.val := by rw [equal]
    _ = _ := by
      simp only [changeBasis, ← Matrix.mul_assoc, orth', Matrix.one_mul]
  have targetCommutes : changeBasis * diagonal target = diagonal target * changeBasis := by
    ext row col
    have entry := congrFun (congrFun commutes row) col
    simp only [mul_diagonal, diagonal_mul] at entry ⊢
    by_cases same : row = col
    · subst col; exact mul_comm ..
    · have zeroEq : changeBasis row col = 0 :=
        (mul_eq_zero.mp (show changeBasis row col * (values col - values row) = 0 by linarith only [entry])).resolve_right
          (sub_ne_zero.mpr (fun eq => same (simple eq).symm))
      simp [zeroEq]
  calc
    _ = second.val * (changeBasis * diagonal target) * first.valᵀ := by
      simp only [changeBasis, ← Matrix.mul_assoc, orth, Matrix.one_mul]
    _ = second.val * (diagonal target * changeBasis) * first.valᵀ := by rw [targetCommutes]
    _ = _ := by simp only [changeBasis, Matrix.mul_assoc, orth, Matrix.mul_one]

theorem transport_plane {label : ℝ} (first second : Rotation)
    (simple : Function.Injective (fun index : Fin 3 => (circle label).val index index))
    (equal : conjugate first (circle label) = conjugate second (circle label)) (x y : ℝ) :
    conjugate first (plane x y) = conjugate second (plane x y) := by
  let values := Polar.eigenvalues !₂[Real.cos label, Real.sin label, 0, 0]
  have diagEq : (circle label).val = diagonal values := plane_values ..
  have injective : Function.Injective values := by simpa only [diagEq, diagonal_apply_eq] using simple
  have sourceEq := congrArg Subtype.val equal
  change first.val * (circle label).val * first.valᵀ = second.val * (circle label).val * second.valᵀ at sourceEq
  rw [diagEq] at sourceEq
  apply Subtype.ext
  change first.val * (plane x y).val * first.valᵀ = second.val * (plane x y).val * second.valᵀ
  rw [plane_values]
  exact transport_simple_diagonal first second injective sourceEq _

end Cartan.FoldedGraphStabilizer
