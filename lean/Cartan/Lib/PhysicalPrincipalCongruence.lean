import Cartan.Lib.PhysicalChamberJets

noncomputable section

open Matrix
open scoped MatrixOrder

namespace Cartan.PhysicalPrincipalCongruence

structure Chart {size : ℕ} (metric form : SqMat size) where
  basis : SqMat size
  curv : Coords size
  unit : IsUnit basis.det
  metric_eq : basisᵀ * metric * basis = 1
  form_eq : basisᵀ * form * basis = diagonal curv

theorem chart_exists {size : ℕ} {metric form : SqMat size} (positive : metric.PosSemidef)
    (unit : IsUnit metric.det) (symm : form.IsHermitian) : Nonempty (Chart metric form) := by
  let root := CFC.sqrt metric
  have root_sq : root * root = metric := by simpa [root, pow_two] using CFC.sq_sqrt metric positive.nonneg
  have root_unit : IsUnit root.det := by
    rw [← root_sq, det_mul] at unit
    exact isUnit_of_mul_isUnit_left unit
  have root_symm : root.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg metric)).isHermitian
  have trans : root⁻¹ᵀ = root⁻¹ := by
    rw [transpose_nonsing_inv, ← conjTranspose_eq_transpose_of_trivial root, root_symm.eq]
  let normalized := root⁻¹ * form * root⁻¹
  have herm : normalized.IsHermitian := by
    change (root⁻¹ * form * root⁻¹)ᴴ = _
    simp only [conjTranspose_mul, symm.eq, conjTranspose_eq_transpose_of_trivial root⁻¹,
      trans, normalized, Matrix.mul_assoc]
  let rotation : SqMat size := herm.eigenvectorUnitary
  have orth : rotationᵀ * rotation = 1 := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact Unitary.coe_star_mul_self herm.eigenvectorUnitary
  have diagonalizes : rotationᵀ * normalized * rotation = diagonal herm.eigenvalues := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact herm.conjStarAlgAut_star_eigenvectorUnitary
  refine ⟨⟨root⁻¹ * rotation, herm.eigenvalues, ?_, ?_, ?_⟩⟩
  · rw [det_mul, det_nonsing_inv, Ring.inverse_eq_inv]
    exact root_unit.inv.mul (Matrix.UnitaryGroup.det_isUnit herm.eigenvectorUnitary)
  · rw [transpose_mul, trans, ← root_sq]
    simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ root_unit,
      Matrix.nonsing_inv_mul_cancel_left _ _ root_unit] using orth
  · rw [transpose_mul, trans]
    simpa only [normalized, Matrix.mul_assoc] using diagonalizes

variable {size : ℕ} {metric form : SqMat size} (chart : Chart metric form)

theorem Chart.cometric : metric⁻¹ = chart.basis * chart.basisᵀ := by
  have transunit : IsUnit chart.basisᵀ.det := by simpa using chart.unit
  have eqn := congrArg (fun mat : SqMat size => chart.basisᵀ⁻¹ * mat * chart.basis⁻¹) chart.metric_eq
  have recover : metric = chart.basisᵀ⁻¹ * chart.basis⁻¹ := by
    simpa only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ transunit,
      Matrix.one_mul, Matrix.mul_nonsing_inv_cancel_right _ _ chart.unit, Matrix.mul_one] using eqn
  calc
   metric⁻¹ = (chart.basisᵀ⁻¹ * chart.basis⁻¹)⁻¹ := congrArg Inv.inv recover
   _ = _ := by rw [Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ chart.unit,
    Matrix.nonsing_inv_nonsing_inv _ transunit]

theorem Chart.moments : (metric⁻¹ * form).trace = ∑ index, chart.curv index ∧
    ((metric⁻¹ * form) * (metric⁻¹ * form)).trace = ∑ index, chart.curv index ^ 2 := by
  have cycle : ∀ mat : SqMat size, (chart.basis * mat * chart.basis⁻¹).trace = mat.trace := by
    intro mat
    rw [trace_mul_cycle, Matrix.nonsing_inv_mul _ chart.unit, Matrix.one_mul]
  have shape : metric⁻¹ * form = chart.basis * diagonal chart.curv * chart.basis⁻¹ := by
    rw [chart.cometric, ← chart.form_eq]
    simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ chart.unit, Matrix.mul_one]
  rw [shape, cycle]
  have square (mat : SqMat size) : (chart.basis * mat * chart.basis⁻¹) *
      (chart.basis * mat * chart.basis⁻¹) = chart.basis * (mat * mat) * chart.basis⁻¹ := by
    simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ chart.unit]
  rw [square, cycle, diagonal_mul_diagonal]
  simp [Matrix.trace_diagonal, pow_two]

theorem congruence_dual {basis metric : SqMat size} (unit : IsUnit basis.det) (slope : Coords size) :
    quadratic (basisᵀ * metric * basis)⁻¹ (basisᵀ *ᵥ slope) = quadratic metric⁻¹ slope := by
  have transunit : IsUnit basisᵀ.det := by simpa using unit
  simp only [quadratic, Matrix.mul_inv_rev, ← Matrix.mulVec_mulVec]
  rw [Matrix.mulVec_mulVec slope, Matrix.nonsing_inv_mul _ transunit, Matrix.one_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    ← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ unit, Matrix.transpose_one, Matrix.one_mulVec]

end Cartan.PhysicalPrincipalCongruence
