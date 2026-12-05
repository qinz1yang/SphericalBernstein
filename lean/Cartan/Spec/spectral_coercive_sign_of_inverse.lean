import Cartan.Defs
import Mathlib.Analysis.InnerProductSpace.Rayleigh

namespace Cartan.Spec

/-- A self-adjoint operator with a quantitatively bounded left inverse admits a commuting self-adjoint involution whose product with the operator has quadratic form at least the gap times the squared norm. -/
def spectral_coercive_sign_of_inverse : Prop :=
  ∀ (Energy : Type) [NormedAddCommGroup Energy] [InnerProductSpace ℝ Energy] [CompleteSpace Energy] (operator inverse : Energy →L[ℝ] Energy) (gap : ℝ), IsSelfAdjoint operator → 0 < gap → inverse * operator = 1 → ‖inverse‖ ≤ 1 / gap → ∃ signOp : Energy →L[ℝ] Energy, IsSelfAdjoint signOp ∧ signOp * signOp = 1 ∧ Commute signOp operator ∧ ∀ vector : Energy, gap * ‖vector‖ ^ 2 ≤ inner ℝ ((signOp * operator) vector) vector

end Cartan.Spec
