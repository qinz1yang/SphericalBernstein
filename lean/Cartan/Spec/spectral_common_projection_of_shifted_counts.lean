import Cartan.Defs
import Cartan.Lib.SpectralFormIndex

namespace Cartan.Spec

/-- Two matching finite variational bounds at ordered cuts give the same below-cut orthogonal spectral projection throughout the closed interval of cuts. Its rank is the certified count and the spectrum misses the half-open interval from the lower cut to the upper cut. -/
def spectral_common_projection_of_shifted_counts : Prop :=
  ∀ (Energy : Type) [NormedAddCommGroup Energy] [InnerProductSpace ℝ Energy] [CompleteSpace Energy] (operator : Energy →L[ℝ] Energy) (lower upper : ℝ) (count : ℕ), IsSelfAdjoint operator → lower < upper → Cartan.Spectral.BracketsIndex count (Cartan.Spectral.shiftedValue operator upper) (Cartan.Spectral.shiftedValue operator lower) → Disjoint (spectrum ℝ operator) (Set.Ico lower upper) ∧ ∃! proj : Energy →L[ℝ] Energy, FiniteDimensional ℝ (LinearMap.range proj.toLinearMap) ∧ Module.finrank ℝ (LinearMap.range proj.toLinearMap) = count ∧ ∀ cut ∈ Set.Icc lower upper, Cartan.Spectral.IsBelowProjection operator cut proj

end Cartan.Spec
