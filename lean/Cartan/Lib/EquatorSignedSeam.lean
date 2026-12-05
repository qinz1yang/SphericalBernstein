import Cartan.Lib.InvariantHyperplaneBlocks

noncomputable section

open Set
open scoped Matrix.Norms.Frobenius Matrix

namespace Cartan.Polar

theorem reflection_blockVector {dim : ℕ} (vector : Fin dim → ℝ) (matrix : traceFree) (height : ℝ) :
    reflection dim (blockVector dim (vector, matrix, height)) =
      blockVector dim (vector, -matrix, -height) := by
  change (split dim 6).symm _ = (split dim 6).symm _
  apply (split dim 6).symm.injective.eq_iff.mpr
  simp [blockVector, coordinates, LinearIsometryEquiv.withLpProdCongr_symm_apply,
    ← map_neg]
  constructor
  · rfl
  · rw [map_neg, map_neg]
    rfl

theorem reflected_block_mem {dim : ℕ} {surface : Set (Sphere (dim + 5))}
    (signed : sigma '' surface = surface) {vector : Fin dim → ℝ} {matrix : traceFree} {height : ℝ}
    (member : blockVector dim (vector, matrix, height) ∈ Round.inSpace surface) :
    blockVector dim (vector, -matrix, -height) ∈ Round.inSpace surface := by
  obtain ⟨point, hpoint, he⟩ := member
  have hm := mem_image_of_mem (sigma (dim := dim)) hpoint
  rw [signed] at hm
  refine ⟨sigma point, hm, ?_⟩
  change reflection dim point.val = _
  rw [he, reflection_blockVector]

theorem conjugated_block_mem {dim : ℕ} {surface : Set (Sphere (dim + 5))}
    (invariance : Invariant dim surface) (rotation : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {vector : Fin dim → ℝ} {matrix : traceFree} {height : ℝ}
    (member : blockVector dim (vector, matrix, height) ∈ Round.inSpace surface) :
    blockVector dim (vector, conjugate rotation matrix, height) ∈ Round.inSpace surface := by
  have hm := mem_image_of_mem (act rotation (1 : Matrix.orthogonalGroup (Fin dim) ℝ)) member
  rw [invariance, act_blockVector] at hm
  simpa [blockAction] using hm

theorem signed_single_fiber_height_zero {dim : ℕ} {surface : Set (Sphere (dim + 5))}
    (invariance : Invariant dim surface) (signed : sigma '' surface = surface)
    {vector : Fin dim → ℝ} {matrix : traceFree} {height : ℝ}
    (seam : ∃ rotation, conjugate rotation (-matrix) = matrix)
    (member : blockVector dim (vector, matrix, height) ∈ Round.inSpace surface)
    (unique : ∀ other, blockVector dim (vector, matrix, other) ∈ Round.inSpace surface → other = height) :
    height = 0 := by
  obtain ⟨rotation, hrot⟩ := seam
  have hm := conjugated_block_mem invariance rotation (reflected_block_mem signed member)
  rw [hrot] at hm
  linarith [unique (-height) hm]

theorem diagonal_seam_conjugate_neg (matrix : traceFree) (size : ℝ)
    (diagonal : matrix.val = Matrix.diagonal ![size, 0, -size]) :
    ∃ rotation, conjugate rotation (-matrix) = matrix := by
  let reversal : Mat := !![0, 0, 1; 0, -1, 0; 1, 0, 0]
  have special : reversal ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_specialOrthogonalGroup_iff]
    refine ⟨(Matrix.mem_orthogonalGroup_iff _ _).mpr ?_, ?_⟩
    · ext row col
      fin_cases row <;> fin_cases col <;>
        norm_num [reversal, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.sum_univ_succ]
    · norm_num [reversal, Matrix.det_fin_three]
  refine ⟨⟨reversal, special⟩, Subtype.ext ?_⟩
  change reversal * (-matrix.val) * reversalᵀ = matrix.val
  rw [diagonal]
  ext row col
  fin_cases row <;> fin_cases col <;>
    norm_num [reversal, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal, Fin.sum_univ_succ,
      Matrix.vecHead, Matrix.vecTail]

theorem signedDeformation_seam_zero {dim : ℕ} {surface : Set (Sphere (dim + 5))}
    {family : ℝ × Round.Space (dim + 6) → Round.Space (dim + 6)}
    (deformation : SignedDeformation surface family) :
    ∃ radius > (0 : ℝ), ∀ time, |time| < radius → ∀ vector matrix height size,
      matrix.val = Matrix.diagonal ![size, 0, -size] →
      blockVector dim (vector, matrix, height) ∈ Round.inSpace (variedSurface surface family time) →
      (∀ other, blockVector dim (vector, matrix, other) ∈
        Round.inSpace (variedSurface surface family time) → other = height) → height = 0 := by
  obtain ⟨_, _, _, radius, hr, ht⟩ := deformation.2.2
  refine ⟨radius, hr, fun time htime vector matrix height size hd hm hu => ?_⟩
  exact signed_single_fiber_height_zero (ht time htime).2.2.1 (ht time htime).2.2.2
    (diagonal_seam_conjugate_neg matrix size hd) hm hu

end Cartan.Polar
