import Cartan.Lib.CartanOrbitSection

noncomputable section

open scoped Matrix Matrix.Norms.Frobenius

namespace Cartan.Polar

open Cartan.Round

def coordOfValues (values : Fin 3 → ℝ) (radius height : ℝ) : Space 4 :=
  !₂[(values 0 - values 1) / 2 * √2, (values 0 + values 1) / 2 * √6, radius, height]

theorem eigenvalues_coordOfValues {values : Fin 3 → ℝ} (hsum : (∑ index, values index) = 0)
    (radius height : ℝ) : eigenvalues (coordOfValues values radius height) = values := by
  have htwo : Real.sqrt 2 ≠ 0 := by positivity
  have hsix : Real.sqrt 6 ≠ 0 := by positivity
  simp [Fin.sum_univ_succ] at hsum
  funext index
  fin_cases index <;> simp [coordOfValues, eigenvalues, htwo, hsix] <;> linarith

theorem coordOfValues_eigenvalues (coord : Space 4) :
    coordOfValues (eigenvalues coord) (coord 2) (coord 3) = coord := by
  apply PiLp.ext
  intro index
  fin_cases index <;> simp [coordOfValues, eigenvalues] <;> field_simp <;> ring

private theorem sorted_diagonal_roots (values : Fin 3 → ℝ) (hordered : Antitone values) :
    (Matrix.diagonal values).charpoly.roots.sort (· ≥ ·) = List.ofFn values := by
  have hroots : (Matrix.diagonal values).charpoly.roots = Finset.univ.val.map values := by
    rw [Matrix.charpoly_diagonal, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  rw [hroots, Fin.univ_val_map, Multiset.coe_sort]
  apply List.mergeSort_of_pairwise
  simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
  exact hordered.sortedGE_ofFn

theorem ordered_values_unique {first second : Fin 3 → ℝ}
    (hfirst : Antitone first) (hsecond : Antitone second)
    (hpoly : (Matrix.diagonal first).charpoly = (Matrix.diagonal second).charpoly) :
    first = second := by
  apply List.ofFn_injective
  rw [← sorted_diagonal_roots first hfirst, ← sorted_diagonal_roots second hsecond, hpoly]

theorem charpoly_polar_conjugate (rotation : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (matrix : traceFree) : (conjugate rotation matrix).val.charpoly = matrix.val.charpoly := by
  change (rotation.val * matrix.val * rotation.valᵀ).charpoly = _
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
    (Matrix.mem_orthogonalGroup_iff' _ _).mp (Matrix.mem_specialOrthogonalGroup_iff.mp
      rotation.property).1, Matrix.one_mul]

end Cartan.Polar
