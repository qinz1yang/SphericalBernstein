import Cartan.Defs

noncomputable section

open scoped Matrix Matrix.Norms.Frobenius

namespace Cartan.Polar

private theorem special_of_orthogonal_diagonalization (matrix : traceFree)
    (values : Fin 3 → ℝ) (changeBasis : Mat)
    (horth : changeBasis ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (hdiag : changeBasis * matrix.val * changeBasisᵀ = Matrix.diagonal values) :
    ∃ rotation : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      (conjugate rotation matrix).val = Matrix.diagonal values := by
  have hmul := (Matrix.mem_orthogonalGroup_iff _ _).mp horth
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hdet
  rcases sq_eq_one_iff.mp (show changeBasis.det ^ 2 = 1 by simpa [sq] using hdet) with h | h
  · exact ⟨⟨changeBasis, Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨horth, h⟩⟩, hdiag⟩
  · have hneg : -changeBasis ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
      apply Matrix.mem_specialOrthogonalGroup_iff.mpr
      exact ⟨(Matrix.mem_orthogonalGroup_iff _ _).mpr (by simpa using hmul),
        by norm_num [Matrix.det_neg, h]⟩
    refine ⟨⟨-changeBasis, hneg⟩, ?_⟩
    change -changeBasis * matrix.val * (-changeBasis)ᵀ = _
    simpa using hdiag

theorem exists_ordered_rotation (matrix : traceFree) :
    ∃ (values : Fin 3 → ℝ) (rotation : Matrix.specialOrthogonalGroup (Fin 3) ℝ),
      Antitone values ∧ (∑ index, values index) = 0 ∧
      (conjugate rotation matrix).val = Matrix.diagonal values := by
  let operator := Matrix.toEuclideanLin matrix.val
  have hsym : operator.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (Matrix.isHermitian_iff_isSymm.mpr matrix.property.1)
  have hrank : Module.finrank ℝ (Vec 3) = 3 := finrank_euclideanSpace_fin
  let eigenBasis := hsym.eigenvectorBasis hrank
  let usual := EuclideanSpace.basisFun (Fin 3) ℝ
  let changeBasis := eigenBasis.toBasis.toMatrix usual.toBasis
  have horth : changeBasis ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    eigenBasis.toMatrix_orthonormalBasis_mem_orthogonal usual
  have htrans : changeBasisᵀ = usual.toBasis.toMatrix eigenBasis.toBasis :=
    left_inv_eq_right_inv ((Matrix.mem_orthogonalGroup_iff' _ _).mp horth)
      (eigenBasis.toBasis.toMatrix_mul_toMatrix_flip usual.toBasis)
  have hop : operator.toMatrix usual.toBasis usual.toBasis = matrix.val :=
    LinearMap.toMatrix_toLin usual.toBasis usual.toBasis matrix.val
  have hdiag : changeBasis * matrix.val * changeBasisᵀ = Matrix.diagonal (hsym.eigenvalues hrank) := by
    rw [htrans, ← hop]
    change eigenBasis.toBasis.toMatrix usual.toBasis * _ * _ = _
    rw [basis_toMatrix_mul_linearMap_toMatrix, linearMap_toMatrix_mul_basis_toMatrix]
    simpa [eigenBasis, Function.comp_def] using hsym.toMatrix_eigenvectorBasis hrank
  obtain ⟨rotation, hrot⟩ := special_of_orthogonal_diagonalization matrix _ changeBasis horth hdiag
  refine ⟨_, rotation, hsym.eigenvalues_antitone hrank, ?_, hrot⟩
  have htrace := (conjugate rotation matrix).property.2
  change (conjugate rotation matrix).val.trace = 0 at htrace
  simpa [hrot] using htrace

end Cartan.Polar
