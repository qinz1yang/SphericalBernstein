import Cartan.Defs
import Cartan.Lib.SpectralFormIndex

namespace Cartan.Spec

/-- A finite upper bound on the negative index gives a finite-dimensional subspace on whose orthogonal complement the shifted form is nonnegative. -/
def spectral_nonnegative_complement_of_capped_index : Prop :=
  ∀ (Energy : Type) [NormedAddCommGroup Energy] [InnerProductSpace ℝ Energy] [CompleteSpace Energy] (operator : Energy →L[ℝ] Energy) (cut : ℝ) (cap : ℕ), IsSelfAdjoint operator → Cartan.Spectral.IndexAtMost (Cartan.Spectral.shiftedValue operator cut) cap → ∃ window : Submodule ℝ Energy, FiniteDimensional ℝ window ∧ ∀ vector ∈ Submodule.orthogonal window, 0 ≤ Cartan.Spectral.shiftedValue operator cut vector

end Cartan.Spec
