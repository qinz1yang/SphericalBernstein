import Cartan.Defs
import Cartan.Lib.SpectralFormIndex

namespace Cartan.Spec

/-- Half the identity minus half the sign is the below-zero orthogonal projection whenever the signed operator has a positive quadratic lower bound. -/
def spectral_below_projection_of_coercive_sign : Prop :=
  ∀ (Energy : Type) [NormedAddCommGroup Energy] [InnerProductSpace ℝ Energy] [CompleteSpace Energy] (operator signOp : Energy →L[ℝ] Energy) (gap : ℝ), 0 < gap → IsSelfAdjoint signOp → signOp * signOp = 1 → Commute signOp operator → (∀ vector : Energy, gap * ‖vector‖ ^ 2 ≤ inner ℝ ((signOp * operator) vector) vector) → Cartan.Spectral.IsBelowProjection operator 0 ((1 / 2 : ℝ) • (1 - signOp))

end Cartan.Spec
