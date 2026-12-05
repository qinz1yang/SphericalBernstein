import Cartan.Defs

noncomputable section

open scoped Matrix Matrix.Norms.Frobenius

namespace Cartan.FoldedSpectralChord

abbrev Rotation := Matrix.specialOrthogonalGroup (Fin 3) ℝ

def orbit (rotation : Rotation) (values : Fin 3 → ℝ) : Mat :=
  rotation.val * Matrix.diagonal values * rotation.valᵀ

private theorem orth_left (rotation : Rotation) : rotation.valᵀ * rotation.val = 1 :=
  (Matrix.mem_orthogonalGroup_iff' _ _).mp (Matrix.mem_specialOrthogonalGroup_iff.mp rotation.property).1

private theorem orth_right (rotation : Rotation) : rotation.val * rotation.valᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff _ _).mp (Matrix.mem_specialOrthogonalGroup_iff.mp rotation.property).1

theorem frobenius_sq (matrix : Mat) : ‖matrix‖ ^ 2 = ∑ row, ∑ col, matrix row col ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp [Real.norm_eq_abs, sq_abs]

private theorem frobenius_trace (matrix : Mat) : ‖matrix‖ ^ 2 = (matrix * matrixᵀ).trace := by
  rw [frobenius_sq]
  simp [Matrix.trace, Matrix.mul_apply, sq]

private theorem norm_change_basis (left right : Rotation) (matrix : Mat) :
    ‖left.valᵀ * matrix * right.val‖ ^ 2 = ‖matrix‖ ^ 2 := by
  rw [frobenius_trace, frobenius_trace, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc right.val, orth_right, Matrix.one_mul]
  rw [← Matrix.mul_assoc matrix, ← Matrix.mul_assoc, Matrix.trace_mul_cycle, orth_right, Matrix.one_mul]

theorem orbit_sub_sq (left right : Rotation) (first second : Fin 3 → ℝ) :
    ‖orbit left first - orbit right second‖ ^ 2 =
      ∑ row, ∑ col, (left.valᵀ * right.val) row col ^ 2 * (first row - second col) ^ 2 := by
  rw [← norm_change_basis left right, frobenius_sq]
  have identity : left.valᵀ * (orbit left first - orbit right second) * right.val =
      Matrix.diagonal first * (left.valᵀ * right.val) - (left.valᵀ * right.val) * Matrix.diagonal second := by
    simp only [orbit, mul_sub, sub_mul, ← Matrix.mul_assoc, orth_left, Matrix.one_mul]
    rw [Matrix.mul_assoc (left.valᵀ * right.val * Matrix.diagonal second), orth_left, Matrix.mul_one,
      Matrix.mul_assoc (Matrix.diagonal first)]
  rw [identity]
  apply Finset.sum_congr rfl
  intro row _
  apply Finset.sum_congr rfl
  intro col _
  rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

theorem orbit_chord_weights (left right : Rotation) :
    ∃ weight : Equiv.Perm (Fin 3) → ℝ, (∀ perm, 0 ≤ weight perm) ∧ (∑ perm, weight perm) = 1 ∧
      ∀ first second : Fin 3 → ℝ, ‖orbit left first - orbit right second‖ ^ 2 =
        ∑ perm, weight perm * ∑ row, (first row - second (perm row)) ^ 2 := by
  let relative := left.valᵀ * right.val
  let weights : Mat := Matrix.of fun row col => relative row col ^ 2
  have rowOrth : relative * relativeᵀ = 1 := by
    simp only [relative, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc right.val, orth_right, Matrix.one_mul, orth_left]
  have colOrth : relativeᵀ * relative = 1 := by
    simp only [relative, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc left.val, orth_right, Matrix.one_mul, orth_left]
  have member : weights ∈ doublyStochastic ℝ (Fin 3) := by
    refine mem_doublyStochastic_iff_sum.mpr ⟨fun row col => sq_nonneg _, fun row => ?_, fun col => ?_⟩
    · simpa [weights, Matrix.mul_apply, sq] using congrArg (fun matrix : Mat => matrix row row) rowOrth
    · simpa [weights, Matrix.mul_apply, sq] using congrArg (fun matrix : Mat => matrix col col) colOrth
  obtain ⟨weight, nonnegative, total, decomp⟩ := exists_eq_sum_perm_of_mem_doublyStochastic member
  refine ⟨weight, nonnegative, total, ?_⟩
  intro first second
  rw [orbit_sub_sq]
  change (∑ row, ∑ col, weights row col * _) = _
  rw [← decomp]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  conv_lhs => enter [2, row]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro perm _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro row _
  simp [Equiv.Perm.permMatrix, apply_ite, ite_mul]

theorem ordered_diagonal_le (left right : Rotation) {first second : Fin 3 → ℝ}
    (ordered : Monovary first second) :
    (∑ row, (first row - second row) ^ 2) ≤ ‖orbit left first - orbit right second‖ ^ 2 := by
  obtain ⟨weight, nonnegative, total, formula⟩ := orbit_chord_weights left right
  rw [formula, ← one_mul (∑ row, (first row - second row) ^ 2), ← total, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro perm _
  apply mul_le_mul_of_nonneg_left _ (nonnegative perm)
  have rearrange := ordered.sum_mul_comp_perm_le_sum_mul (σ := perm)
  have same := Equiv.sum_comp perm (fun row => second row ^ 2)
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  linarith

theorem fixed_orbit_control {first second : Fin 3 → ℝ} {bound : ℝ} (nonnegative : 0 ≤ bound)
    (gaps : ∀ row col, |first row - first col| ≤ bound * |second row - second col|)
    (left right : Rotation) :
    ‖orbit left first - orbit right first‖ ≤ bound * ‖orbit left second - orbit right second‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg nonnegative (norm_nonneg _))).mp
  rw [mul_pow, orbit_sub_sq, orbit_sub_sq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro row _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro col _
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  simpa only [mul_pow, sq_abs] using
    (sq_le_sq₀ (abs_nonneg _) (mul_nonneg nonnegative (abs_nonneg _))).mpr (gaps row col)

end Cartan.FoldedSpectralChord
