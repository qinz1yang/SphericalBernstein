import Cartan.Lib.PolarSectionBlocks

noncomputable section

open scoped Matrix Matrix.Norms.Frobenius

namespace Cartan.Polar

open Cartan.Round

theorem eigenvalues_reorder (coord : Space 4) (perm : Equiv.Perm (Fin 3)) (sign : ℝ) :
    eigenvalues (reorder coord perm sign) = eigenvalues coord ∘ perm := by
  let values := eigenvalues coord ∘ perm
  have hsum : ∑ index, values index = 0 := by
    change ∑ index, eigenvalues coord (perm index) = 0
    rw [Equiv.sum_comp perm]
    simp [eigenvalues, Fin.sum_univ_succ]
    ring
  have htrace : values 0 + values 1 + values 2 = 0 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hsum
  let axial := (values 0 + values 1 - 2 * values 2) / √6 / √6
  let diag := (values 0 - values 1) / √2 / √2
  change ![axial + diag, axial - diag, -2 * axial] = values
  funext index
  fin_cases index <;>
    norm_num [axial, diag, div_div, Real.mul_self_sqrt] <;> linarith

theorem exists_rotation_permuting_diagonal (perm : Equiv.Perm (Fin 3)) :
    ∃ rotation : Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ values : Fin 3 → ℝ,
      rotation.val * Matrix.diagonal values * rotation.valᵀ = Matrix.diagonal (values ∘ perm) := by
  let permMat := perm.permMatrix ℝ
  have horth : permMat * permMatᵀ = 1 := by
    dsimp only [permMat]
    rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul]
    simp
  have hconj (values : Fin 3 → ℝ) : permMat * Matrix.diagonal values * permMatᵀ =
      Matrix.diagonal (values ∘ perm) := by
    dsimp only [permMat]
    rw [Matrix.transpose_permMatrix, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
    exact Matrix.submatrix_diagonal_equiv values perm
  have hsq : permMat.det ^ 2 = 1 := by
    simpa only [pow_two, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one]
      using congrArg Matrix.det horth
  rcases sq_eq_one_iff.mp hsq with hpos | hneg
  · exact ⟨⟨permMat, Matrix.mem_specialOrthogonalGroup_iff.mpr
      ⟨(Matrix.mem_orthogonalGroup_iff _ _).mpr horth, hpos⟩⟩, hconj⟩
  · refine ⟨⟨-permMat, Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨?_, ?_⟩⟩, ?_⟩
    · apply (Matrix.mem_orthogonalGroup_iff _ _).mpr
      simp [Matrix.transpose_neg, horth]
    · norm_num [Matrix.det_neg, hneg]
    · intro values
      simpa [Matrix.transpose_neg] using hconj values

theorem sameOrbit_sectionPoint_reorder (dim : ℕ) (coord : Space 4) (perm : Equiv.Perm (Fin 3))
    (sign : ℝ) (hsign : sign = 1 ∨ sign = -1) :
    SameOrbit dim (sectionPoint dim coord) (sectionPoint dim (reorder coord perm sign)) := by
  obtain ⟨rotation, hrot⟩ := exists_rotation_permuting_diagonal perm
  obtain ⟨orthogonal, hax⟩ : ∃ orthogonal : Matrix.orthogonalGroup (Fin dim) ℝ,
      ∀ vector : Fin dim → ℝ, orthogonal.val.mulVec vector = fun index => sign * vector index := by
    rcases hsign with rfl | rfl
    · refine ⟨⟨1, (Matrix.mem_orthogonalGroup_iff _ _).mpr (by simp)⟩, ?_⟩
      intro vector
      simp
    · refine ⟨⟨-1, (Matrix.mem_orthogonalGroup_iff _ _).mpr (by simp [Matrix.transpose_neg])⟩, ?_⟩
      intro vector
      funext index
      simp [Matrix.neg_mulVec]
  refine ⟨rotation, orthogonal, (coordinates dim).injective ?_⟩
  rw [act, LinearIsometryEquiv.apply_symm_apply]
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · apply PiLp.ext
    intro index
    change (orthogonal.val.mulVec (coordinates dim (sectionPoint dim coord)).fst.ofLp) index =
      (coordinates dim (sectionPoint dim (reorder coord perm sign))).fst index
    rw [hax, sectionPoint_axial_block, sectionPoint_axial_block]
    by_cases hzero : index.val = 0 <;> simp [hzero, reorder]
  · apply WithLp.ofLp_injective 2
    apply Prod.ext
    · apply Subtype.ext
      change rotation.val * (coordinates dim (sectionPoint dim coord)).snd.fst.val * rotation.valᵀ =
        (coordinates dim (sectionPoint dim (reorder coord perm sign))).snd.fst.val
      rw [sectionPoint_diagonal_block, sectionPoint_diagonal_block, hrot, eigenvalues_reorder]
    · change (coordinates dim (sectionPoint dim coord)).snd.snd =
        (coordinates dim (sectionPoint dim (reorder coord perm sign))).snd.snd
      rw [sectionPoint_height_block, sectionPoint_height_block]
      rfl

end Cartan.Polar
