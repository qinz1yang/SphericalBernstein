import Cartan.Lib.FoldedCayleySignedCoordinates

noncomputable section

open Matrix
open scoped Matrix.Norms.Frobenius

namespace Cartan.FoldedCayleyTensorCongruence

open FoldedCayleySignedCoordinates

def Transforms (field : Coords 6 → SqMat 6) (factor : ℝ) : Prop :=
  ∀ point row col, field (reflectCoord point) row col =
    factor * (coordSign row * coordSign col) * field point (indexPerm row) (indexPerm col)

private def matrixLinear (factor : ℝ) : SqMat 6 →ₗ[ℝ] SqMat 6 where
  toFun matrix := Matrix.of fun row col =>
    factor * (coordSign row * coordSign col) * matrix (indexPerm row) (indexPerm col)
  map_add' first second := by ext row col; simp [mul_add]
  map_smul' scalar matrix := by ext row col; simp; ring

private def matrixMotion (factor : ℝ) (unit : factor ^ 2 = 1) : SqMat 6 ≃L[ℝ] SqMat 6 :=
  (LinearEquiv.ofInvolutive (matrixLinear factor) (by
    intro matrix
    ext row col
    simp only [matrixLinear, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, sign_perm, perm_twice]
    ring_nf
    simp [unit])).toContinuousLinearEquiv

theorem derivative_transform {field : Coords 6 → SqMat 6} {factor : ℝ} (unit : factor ^ 2 = 1)
    (law : Transforms field factor) (point : Coords 6) (axis row col : Fin 6) :
    coordinateDeriv field (reflectCoord point) axis row col =
      coordSign axis * (factor * (coordSign row * coordSign col) *
        coordinateDeriv field point (indexPerm axis) (indexPerm row) (indexPerm col)) := by
  have full (coord : Coords 6) : field (reflectCoord coord) = matrixMotion factor unit (field coord) := by
    ext first second
    exact law coord first second
  exact congrArg (fun matrix : SqMat 6 => matrix row col)
    (coordinateDeriv_reflect field (matrixMotion factor unit) full point axis)

theorem inverse_transform {metric : Coords 6 → SqMat 6} (law : Transforms metric 1)
    (point : Coords 6) (row col : Fin 6) :
    (metric (reflectCoord point))⁻¹ row col = coordSign row * coordSign col *
      (metric point)⁻¹ (indexPerm row) (indexPerm col) := by
  let signs : SqMat 6 := diagonal coordSign
  have square : signs * signs = 1 := by
    rw [show signs * signs = diagonal (fun axis => coordSign axis * coordSign axis) from diagonal_mul_diagonal ..]
    simp only [← sq, sign_square, diagonal_one]
  have invSigns : signs⁻¹ = signs := Matrix.inv_eq_left_inv square
  have full : metric (reflectCoord point) = signs * (metric point).submatrix indexPerm indexPerm * signs := by
    ext first second
    rw [law, one_mul]
    simp only [signs, mul_diagonal, diagonal_mul, submatrix_apply]
    ring
  rw [full, Matrix.mul_inv_rev, Matrix.mul_inv_rev, invSigns, Matrix.inv_submatrix_equiv]
  simp only [signs, diagonal_mul, mul_diagonal, submatrix_apply]
  ring

theorem quadratic_transform {field : Coords 6 → SqMat 6} {factor : ℝ} (law : Transforms field factor)
    (point weights : Coords 6) : quadratic (field (reflectCoord point)) (reflectCoord weights) =
      factor * quadratic (field point) weights := by
  simp only [quadratic, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Fintype.sum_equiv indexPerm _ _ fun row => ?_
  refine Fintype.sum_equiv indexPerm _ _ fun col => ?_
  rw [law]
  simp only [reflectCoord]
  ring_nf
  simp [sign_square]

end Cartan.FoldedCayleyTensorCongruence
