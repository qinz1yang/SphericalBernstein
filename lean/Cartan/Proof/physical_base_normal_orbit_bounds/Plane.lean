import Cartan.Spec.physical_base_normal_orbit_bounds

noncomputable section

open scoped Matrix Matrix.Norms.Frobenius ContDiff

namespace Cartan.PhysicalNormalOrbitPlane

open PhysicalChamberOrbitChords

private def turn (time : ℝ) : Mat :=
  !![Real.cos time, -Real.sin time, 0; Real.sin time, Real.cos time, 0; 0, 0, 1]

private def rotation (time : ℝ) : Rotation := by
  refine ⟨turn time, Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨?_, ?_⟩⟩
  · apply (Matrix.mem_orthogonalGroup_iff _ _).mpr
    ext row col
    fin_cases row <;> fin_cases col <;>
      norm_num [turn, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply, Matrix.transpose_apply] <;>
      nlinarith [Real.sin_sq_add_cos_sq time]
  · norm_num [turn, Matrix.det_fin_three] <;> nlinarith [Real.sin_sq_add_cos_sq time]

private def diagDirection : Vec 5 := !₂[-Real.sqrt 2, 0, 0, 0, 0]

def offDirection : Vec 5 := !₂[0, 0, Real.sqrt 2, 0, 0]

theorem offDirection_ne : offDirection ≠ 0 := by
  intro vanish
  have coord := congrArg (fun vec : Vec 5 => vec 2) vanish
  norm_num [offDirection] at coord

private theorem frame_turn (values : Fin 3 → ℝ) (time : ℝ) :
    frameCoords (turn time * Matrix.diagonal values * (turn time)ᵀ) =
      frameCoords (Matrix.diagonal values) +
        ((values 0 - values 1) * Real.sin time ^ 2) • diagDirection +
        ((values 0 - values 1) * (Real.sin time * Real.cos time)) • offDirection := by
  have cosSq : Real.cos time ^ 2 = 1 - Real.sin time ^ 2 := by linarith [Real.sin_sq_add_cos_sq time]
  ext slot
  fin_cases slot <;>
    norm_num [frameCoords, turn, diagDirection, offDirection, Matrix.mul_apply,
      Matrix.diagonal, Matrix.transpose_apply, Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] <;>
    ring_nf <;> try rw [cosSq] <;> ring

private theorem reordered_plane (perm : Equiv.Perm (Fin 3)) : ∃ rot : ℝ → Rotation,
    ∀ coord time, frame.symm (block (rot time) coord) =
      frameCoords (Matrix.diagonal (Polar.eigenvalues coord ∘ perm)) +
        (((Polar.eigenvalues coord (perm 0) - Polar.eigenvalues coord (perm 1)) * Real.sin time ^ 2)) • diagDirection +
        (((Polar.eigenvalues coord (perm 0) - Polar.eigenvalues coord (perm 1)) * (Real.sin time * Real.cos time))) • offDirection := by
  obtain ⟨pre, permutes⟩ := Polar.exists_rotation_permuting_diagonal perm
  refine ⟨fun time => rotation time * pre, fun coord time => ?_⟩
  change frameCoords ((turn time * pre.val) * (frame _).val * (turn time * pre.val)ᵀ) = _
  rw [Polar.section_frame_diagonal]
  have group (diag : Mat) : turn time * pre.val * diag * (turn time * pre.val)ᵀ =
      turn time * (pre.val * diag * pre.valᵀ) * (turn time)ᵀ := by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [group, permutes]
  exact frame_turn _ _

theorem gap_curve (row col : Fin 3) (distinct : row ≠ col) : ∃ rot : ℝ → Rotation,
    (∀ coord, ContDiff ℝ 1 (fun time => frame.symm (block (rot time) coord))) ∧
      ∀ coord, HasDerivAt (fun time => frame.symm (block (rot time) coord))
        ((Polar.eigenvalues coord row - Polar.eigenvalues coord col) • offDirection) 0 := by
  have existsPerm : ∀ first second : Fin 3, first ≠ second →
      ∃ perm : Equiv.Perm (Fin 3), perm 0 = first ∧ perm 1 = second := by decide
  obtain ⟨perm, first, second⟩ := existsPerm row col distinct
  obtain ⟨rot, formula⟩ := reordered_plane perm
  simp only [first, second] at formula
  refine ⟨rot, ?_, ?_⟩
  · intro coord
    simp_rw [formula]; fun_prop
  · intro coord
    let gap := Polar.eigenvalues coord row - Polar.eigenvalues coord col
    have squ : HasDerivAt (fun time => gap * (Real.sin time) ^ 2) 0 0 := by
      simpa using (((Real.hasDerivAt_sin 0).pow 2).const_mul gap)
    have mixed : HasDerivAt (fun time => gap * (Real.sin time * Real.cos time)) gap 0 := by
      simpa using (((Real.hasDerivAt_sin 0).mul (Real.hasDerivAt_cos 0)).const_mul gap)
    simp_rw [formula]
    simpa [Pi.add_def, gap] using (((hasDerivAt_const (0 : ℝ) (frameCoords (Matrix.diagonal (Polar.eigenvalues coord ∘ perm)))).add
      (squ.smul_const diagDirection)).add (mixed.smul_const offDirection))

end Cartan.PhysicalNormalOrbitPlane
