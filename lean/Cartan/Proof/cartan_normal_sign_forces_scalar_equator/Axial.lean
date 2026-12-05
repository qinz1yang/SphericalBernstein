import Cartan.Lib.PolarOrthogonalActions

namespace Cartan.Proof.NormalEquator

theorem axial_eq_zero {dim : ℕ} (hdim : 2 ≤ dim) (vector : Vec dim)
    (signed : ∀ orthogonal : Matrix.orthogonalGroup (Fin dim) ℝ,
      WithLp.toLp 2 (orthogonal.val.mulVec vector.ofLp) = vector ∨
      WithLp.toLp 2 (orthogonal.val.mulVec vector.ofLp) = -vector) : vector = 0 := by
  letI : Nontrivial (Fin dim) := Fin.nontrivial_iff_two_le.mpr hdim
  apply PiLp.ext
  intro index
  change vector index = 0
  obtain ⟨other, hne⟩ := exists_ne index
  obtain ⟨orthogonal, hmap⟩ := Polar.exists_axial_orthogonal vector
    (EuclideanSpace.single other ‖vector‖) (by simp)
  have hsign := signed orthogonal
  rw [hmap] at hsign
  rcases hsign with hpos | hneg
  · simpa [PiLp.single_apply, hne.symm] using congrArg (fun vec : Vec dim => vec index) hpos.symm
  · simpa [PiLp.single_apply, hne.symm] using congrArg (fun vec : Vec dim => vec index) hneg.symm

end Cartan.Proof.NormalEquator
