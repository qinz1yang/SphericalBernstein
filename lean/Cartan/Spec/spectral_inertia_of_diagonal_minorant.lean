import Cartan.Defs
import Cartan.Lib.SpectralFormIndex

namespace Cartan.Spec

/-- An invertible congruence placing a real matrix above a diagonal form bounds its negative index by the number of negative diagonal entries and supplies a positive plane of dimension equal to the number of positive entries. -/
def spectral_inertia_of_diagonal_minorant : Prop :=
  ∀ (size : ℕ) (matrix change : Matrix (Fin size) (Fin size) ℝ) (diagonal : Fin size → ℝ), change.det ≠ 0 → (change.transpose * matrix * change - Matrix.diagonal diagonal).PosSemidef → Cartan.Spectral.IndexAtMost (Cartan.Spectral.matrixValue matrix) ((Finset.univ.filter (fun index => diagonal index < 0)).card) ∧ Cartan.Spectral.HasNegativePlane (fun vector => -Cartan.Spectral.matrixValue matrix vector) ((Finset.univ.filter (fun index => 0 < diagonal index)).card)

end Cartan.Spec
