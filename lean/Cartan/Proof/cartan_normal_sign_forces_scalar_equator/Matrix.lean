import Cartan.Lib.PolarOrderedDiagonalization
import Cartan.Lib.PolarSectionReordering

open scoped Matrix Matrix.Norms.Frobenius

namespace Cartan.Proof.NormalEquator

theorem matrix_eq_zero (matrix : traceFree)
    (signed : ∀ rotation : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      (conjugate rotation matrix).val = matrix.val ∨
      (conjugate rotation matrix).val = -matrix.val) : matrix = 0 := by
  obtain ⟨values, rotation, _, _, hdiag⟩ := Polar.exists_ordered_rotation matrix
  obtain ⟨entries, hentries⟩ : ∃ entries : Fin 3 → ℝ, matrix.val = Matrix.diagonal entries := by
    rcases signed rotation with hpos | hneg
    · exact ⟨values, hpos.symm.trans hdiag⟩
    · refine ⟨fun index => -values index, ?_⟩
      simpa only [neg_neg, Matrix.diagonal_neg] using congrArg Neg.neg (hneg.symm.trans hdiag)
  have htrace : matrix.val.trace = 0 := matrix.property.2
  rw [hentries, Matrix.trace_diagonal, Fin.sum_univ_three] at htrace
  obtain ⟨cycle, hcycle⟩ := Polar.exists_rotation_permuting_diagonal (finRotate 3)
  have hsign : entries ∘ finRotate 3 = entries ∨ entries ∘ finRotate 3 = (fun index => -entries index) := by
    rcases signed cycle with hpos | hneg
    · left
      apply Matrix.diagonal_injective
      simpa only [conjugate, hentries, hcycle] using hpos
    · right
      apply Matrix.diagonal_injective
      simpa only [conjugate, hentries, hcycle, Matrix.diagonal_neg] using hneg
  have hall : entries = 0 := by
    rcases hsign with sign | sign
    all_goals
      have first := congrFun sign 0
      have second := congrFun sign 1
      have third := congrFun sign 2
      simp only [Function.comp_apply, show finRotate 3 0 = 1 by decide,
        show finRotate 3 1 = 2 by decide, show finRotate 3 2 = 0 by decide] at first second third
      have zeroEntry : entries 0 = 0 := by linarith only [first, second, third, htrace]
      have oneEntry : entries 1 = 0 := by linarith only [first, second, third, htrace]
      have twoEntry : entries 2 = 0 := by linarith only [first, second, third, htrace]
      funext index <;> fin_cases index <;> assumption
  apply Subtype.ext
  simp [hentries, hall]

end Cartan.Proof.NormalEquator
