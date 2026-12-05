import Cartan.Defs
import Cartan.Lib.SpectralFormIndex

namespace Cartan.Spec

/-- Assume that a negative direction in any closed invariant subspace supplies a below-cut eigenvector there. An index cap then yields a below-cut orthogonal projection of finite rank at most the cap. -/
def spectral_finite_projection_of_eigenvector_extraction : Prop :=
  ∀ (Energy : Type) [NormedAddCommGroup Energy] [InnerProductSpace ℝ Energy] [CompleteSpace Energy] (operator : Energy →L[ℝ] Energy) (cut : ℝ) (cap : ℕ), IsSelfAdjoint operator → Cartan.Spectral.IndexAtMost (Cartan.Spectral.shiftedValue operator cut) cap → (∀ space : Submodule ℝ Energy, IsClosed (space : Set Energy) → (∀ vector ∈ space, operator vector ∈ space) → (∃ vector ∈ space, Cartan.Spectral.shiftedValue operator cut vector < 0) → ∃ value : ℝ, value < cut ∧ ∃ vector ∈ space, vector ≠ 0 ∧ operator vector = value • vector) → ∃ proj : Energy →L[ℝ] Energy, Cartan.Spectral.IsBelowProjection operator cut proj ∧ FiniteDimensional ℝ (LinearMap.range proj.toLinearMap) ∧ Module.finrank ℝ (LinearMap.range proj.toLinearMap) ≤ cap

end Cartan.Spec
