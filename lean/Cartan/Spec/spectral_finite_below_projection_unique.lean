import Cartan.Defs
import Cartan.Lib.SpectralFormIndex

namespace Cartan.Spec

/-- Two finite-rank below-cut orthogonal projections for the same self-adjoint operator and cut are equal. -/
def spectral_finite_below_projection_unique : Prop :=
  ∀ (Energy : Type) [NormedAddCommGroup Energy] [InnerProductSpace ℝ Energy] [CompleteSpace Energy] (operator : Energy →L[ℝ] Energy) (cut : ℝ) (first second : Energy →L[ℝ] Energy), IsSelfAdjoint operator → FiniteDimensional ℝ (LinearMap.range first.toLinearMap) → FiniteDimensional ℝ (LinearMap.range second.toLinearMap) → Cartan.Spectral.IsBelowProjection operator cut first → Cartan.Spectral.IsBelowProjection operator cut second → first = second

end Cartan.Spec
