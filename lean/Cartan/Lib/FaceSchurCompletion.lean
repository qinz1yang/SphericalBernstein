import Cartan.Defs

noncomputable section

open Matrix
open scoped Matrix

namespace Cartan.FaceSchurCompletion

variable {size : ℕ}

theorem dual_gradient_bound {matrix : SqMat size} (positive : matrix.PosDef)
    (velocity load : Coords size) :
    2 * (load ⬝ᵥ velocity) - quadratic matrix⁻¹ load ≤ quadratic matrix velocity := by
  let solve := matrix⁻¹ *ᵥ load
  have solve_eq : matrix *ᵥ solve = load := by
    change matrix *ᵥ (matrix⁻¹ *ᵥ load) = load
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr positive.det_pos.ne'), one_mulVec]
  have pos := positive.posSemidef.dotProduct_mulVec_nonneg (velocity - solve)
  have symmetric : matrix.IsSymm := by simpa [Matrix.IsHermitian, Matrix.IsSymm] using positive.isHermitian
  have cross : solve ⬝ᵥ matrix *ᵥ velocity = velocity ⬝ᵥ matrix *ᵥ solve := symmetric.dotProduct_mulVec_comm
  rw [solve_eq, dotProduct_comm velocity load] at cross
  simp only [star_trivial, mulVec_sub, solve_eq, sub_dotProduct, dotProduct_sub, cross,
    dotProduct_comm velocity load] at pos
  change 2 * (load ⬝ᵥ velocity) - load ⬝ᵥ solve ≤ velocity ⬝ᵥ matrix *ᵥ velocity
  rw [dotProduct_comm load solve]
  linarith

theorem inverse_gram_bound {upper gram : SqMat size} (positive : upper.PosDef)
    (majorant : (upper - gram).PosSemidef) (moments : Coords size) {energy : ℝ}
    (dual : ∀ weights : Coords size, 2 * (weights ⬝ᵥ moments) - quadratic gram weights ≤ energy) :
    quadratic upper⁻¹ moments ≤ energy := by
  let weights := upper⁻¹ *ᵥ moments
  have solve_eq : upper *ᵥ weights = moments := by
    change upper *ᵥ (upper⁻¹ *ᵥ moments) = moments
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr positive.det_pos.ne'), one_mulVec]
  have compare := majorant.dotProduct_mulVec_nonneg weights
  simp only [star_trivial, sub_mulVec, dotProduct_sub, solve_eq] at compare
  have bound := dual weights
  unfold quadratic at bound ⊢
  change moments ⬝ᵥ weights ≤ energy
  rw [dotProduct_comm moments weights]
  linarith

theorem eliminate_mean (principal : SqMat size) (symmetric : principal.IsSymm)
    (offset faces : Coords size) (mean cost weight : ℝ) (weight_nonneg : 0 ≤ weight)
    (pivot_pos : 0 < quadratic principal offset - cost) :
    quadratic (Matrix.of fun first second => weight * (principal first second -
      (principal *ᵥ offset) first * (principal *ᵥ offset) second /
        (quadratic principal offset - cost))) faces ≤
    weight * (quadratic principal (faces - mean • offset) - cost * mean ^ 2) := by
  let coupled := principal *ᵥ offset
  let pivot := quadratic principal offset - cost
  have matrix_eq : (Matrix.of fun first second => weight * (principal first second -
        coupled first * coupled second / pivot)) =
      weight • (principal - pivot⁻¹ • vecMulVec coupled coupled) := by
    ext first second
    simp [vecMulVec, div_eq_mul_inv, mul_comm]
  rw [matrix_eq]
  have cross : offset ⬝ᵥ principal *ᵥ faces = faces ⬝ᵥ principal *ᵥ offset := symmetric.dotProduct_mulVec_comm
  simp only [quadratic, smul_mulVec, dotProduct_smul, sub_mulVec, dotProduct_sub,
    vecMulVec_mulVec, mulVec_sub, mulVec_smul, sub_dotProduct, smul_dotProduct,
    smul_eq_mul, cross, show principal *ᵥ offset = coupled from rfl,
    dotProduct_comm coupled faces]
  apply mul_le_mul_of_nonneg_left _ weight_nonneg
  have pivot_eq : pivot = offset ⬝ᵥ coupled - cost := rfl
  have pos : 0 < pivot := pivot_pos
  have square := sq_nonneg ((faces ⬝ᵥ coupled) - mean * pivot)
  have identity : pivot⁻¹ * pivot = 1 := inv_mul_cancel₀ pos.ne'
  change faces ⬝ᵥ principal *ᵥ faces - pivot⁻¹ * ((faces ⬝ᵥ coupled) * (faces ⬝ᵥ coupled)) ≤ _
  have reduced : faces ⬝ᵥ principal *ᵥ faces - mean * (faces ⬝ᵥ coupled) -
      mean * (faces ⬝ᵥ coupled - mean * (offset ⬝ᵥ coupled)) - cost * mean ^ 2 =
      faces ⬝ᵥ principal *ᵥ faces - 2 * mean * (faces ⬝ᵥ coupled) + mean ^ 2 * pivot := by
    rw [pivot_eq]
    ring
  rw [reduced]
  apply (le_of_mul_le_mul_right (a := pivot) _ pos)
  calc
    _ = (faces ⬝ᵥ principal *ᵥ faces) * pivot - (faces ⬝ᵥ coupled) ^ 2 := by
      field_simp [pos.ne']
    _ ≤ _ := by nlinarith only [square]

end Cartan.FaceSchurCompletion
