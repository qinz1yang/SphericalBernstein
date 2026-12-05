import Cartan.Lib.RoundPatchCalculus

noncomputable section

open scoped Matrix

namespace Cartan.GaussianAffineSection

open Cartan.Round Matrix

theorem scaled_update_inverse {dim : ℕ} (gram : Square dim) (heights : Fin dim → ℝ)
    (symmetric : gramᵀ = gram) (unit : IsUnit gram.det) {height length scale : ℝ}
    (height_ne : height ≠ 0) (length_ne : length ≠ 0) (scale_ne : scale ≠ 0)
    (contraction : heights ⬝ᵥ (gram⁻¹ *ᵥ heights) = length ^ 2 - height ^ 2) :
    (scale ^ 2 • (gram + (height ^ 2)⁻¹ • vecMulVec heights heights))⁻¹ =
      (scale ^ 2)⁻¹ • (gram⁻¹ - (length ^ 2)⁻¹ • vecMulVec (gram⁻¹ *ᵥ heights) (gram⁻¹ *ᵥ heights)) := by
  let coeff := gram⁻¹ *ᵥ heights
  have raised : gram *ᵥ coeff = heights := by
    rw [show coeff = gram⁻¹ *ᵥ heights from rfl, mulVec_mulVec, mul_nonsing_inv _ unit, one_mulVec]
  have dual : heights ᵥ* gram⁻¹ = coeff := by
    dsimp only [coeff]
    rw [← vecMul_transpose gram⁻¹ heights, transpose_nonsing_inv, symmetric]
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 scale_ne), one_smul]
  rw [add_mul, mul_sub, mul_sub, mul_nonsing_inv _ unit, Matrix.mul_smul,
    mul_vecMulVec, raised, Matrix.smul_mul, vecMulVec_mul, dual,
    Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec, contraction, vecMulVec_smul]
  ext row col
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp [height_ne, length_ne] <;> ring

theorem scaled_trace_contraction {dim : ℕ} (gramInv form : Square dim) (coeff : Fin dim → ℝ)
    (metricScale formScale correction : ℝ) :
    ((metricScale • (gramInv - correction • vecMulVec coeff coeff)) * (formScale • form)).trace =
      (metricScale * formScale) * ((gramInv * form).trace -
        correction * ∑ row, ∑ col, coeff row * coeff col * form row col) := by
  have rankTrace : (vecMulVec coeff coeff * form).trace =
      ∑ row, ∑ col, coeff row * coeff col * form row col := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun row _ => Finset.sum_congr rfl fun col _ => by ring
  rw [Matrix.smul_mul, Matrix.mul_smul, sub_mul, Matrix.smul_mul, smul_smul,
    Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul, rankTrace]
  rfl

end Cartan.GaussianAffineSection
