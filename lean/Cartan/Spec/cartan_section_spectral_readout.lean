import Cartan.Defs
import Cartan.Lib.WallSpectralSection

namespace Cartan.Spec

/-- Reading the matrix eigenvalues, axial norm and height gives a norm-preserving orbit invariant. On the section the result differs from the input by a permitted eigenvalue permutation and axial sign. -/
def cartan_section_spectral_readout : Prop :=
  ∀ (k : ℕ), 1 ≤ k → (∀ point : Cartan.Round.Space (k + 6), ‖Cartan.Polar.spectralSection k point‖ = ‖point‖) ∧ (∀ (rotation : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (orthogonal : Matrix.orthogonalGroup (Fin k) ℝ) (point : Cartan.Round.Space (k + 6)), Cartan.Polar.spectralSection k (Cartan.act rotation orthogonal point) = Cartan.Polar.spectralSection k point) ∧ ∀ coord : Cartan.Round.Space 4, ∃ (perm : Equiv.Perm (Fin 3)) (sign : ℝ), (sign = 1 ∨ sign = -1) ∧ Cartan.Polar.spectralSection k (Cartan.Polar.sectionPoint k coord) = Cartan.Polar.reorder coord perm sign

end Cartan.Spec
