import Cartan.Defs
import Cartan.Lib.SpectralFormIndex

namespace Cartan.Spec

/-- If one finite-rank projection qualifies at both endpoints, every point of the half-open interval belongs to the real resolvent set. -/
def spectral_resolvent_interval_of_finite_below_projection : Prop :=
  ∀ (Energy : Type) [NormedAddCommGroup Energy] [InnerProductSpace ℝ Energy] [CompleteSpace Energy] (operator proj : Energy →L[ℝ] Energy) (lower upper : ℝ), IsSelfAdjoint operator → lower < upper → FiniteDimensional ℝ (LinearMap.range proj.toLinearMap) → Cartan.Spectral.IsBelowProjection operator lower proj → Cartan.Spectral.IsBelowProjection operator upper proj → Disjoint (spectrum ℝ operator) (Set.Ico lower upper)

end Cartan.Spec
