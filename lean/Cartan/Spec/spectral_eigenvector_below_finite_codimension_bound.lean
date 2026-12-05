import Cartan.Defs
import Cartan.Lib.SpectralFormIndex

namespace Cartan.Spec

/-- Suppose the Rayleigh quotient is at least the cut on the orthogonal complement of a finite-dimensional subspace. A closed invariant subspace containing a direction below the cut contains an eigenvector below the cut. -/
def spectral_eigenvector_below_finite_codimension_bound : Prop :=
  ∀ (Energy : Type) [NormedAddCommGroup Energy] [InnerProductSpace ℝ Energy] [CompleteSpace Energy] (operator : Energy →L[ℝ] Energy) (cut : ℝ) (window : Submodule ℝ Energy), IsSelfAdjoint operator → FiniteDimensional ℝ window → (∀ vector ∈ Submodule.orthogonal window, 0 ≤ Cartan.Spectral.shiftedValue operator cut vector) → ∀ space : Submodule ℝ Energy, IsClosed (space : Set Energy) → (∀ vector ∈ space, operator vector ∈ space) → (∃ vector ∈ space, Cartan.Spectral.shiftedValue operator cut vector < 0) → ∃ value : ℝ, value < cut ∧ ∃ vector ∈ space, vector ≠ 0 ∧ operator vector = value • vector

end Cartan.Spec
