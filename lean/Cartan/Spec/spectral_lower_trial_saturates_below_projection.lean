import Cartan.Defs
import Cartan.Lib.SpectralFormIndex

namespace Cartan.Spec

/-- If a negative plane at the lower cut has dimension equal to an upper bound on the rank of an upper-cut projection, the projection has that rank and qualifies at the lower cut as well. -/
def spectral_lower_trial_saturates_below_projection : Prop :=
  ∀ (Energy : Type) [NormedAddCommGroup Energy] [InnerProductSpace ℝ Energy] [CompleteSpace Energy] (operator proj : Energy →L[ℝ] Energy) (lower upper : ℝ) (count : ℕ), lower ≤ upper → Cartan.Spectral.IsBelowProjection operator upper proj → FiniteDimensional ℝ (LinearMap.range proj.toLinearMap) → Module.finrank ℝ (LinearMap.range proj.toLinearMap) ≤ count → Cartan.Spectral.HasNegativePlane (Cartan.Spectral.shiftedValue operator lower) count → Module.finrank ℝ (LinearMap.range proj.toLinearMap) = count ∧ Cartan.Spectral.IsBelowProjection operator lower proj

end Cartan.Spec
