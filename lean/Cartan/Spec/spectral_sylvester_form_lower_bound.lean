import Cartan.Defs
import Mathlib.Analysis.InnerProductSpace.Rayleigh

namespace Cartan.Spec

/-- For two self-adjoint coefficients, the sum of their quadratic lower bounds times the norm of any test operator is at most the norm of its Sylvester expression. -/
def spectral_sylvester_form_lower_bound : Prop :=
  ∀ (Energy : Type) [NormedAddCommGroup Energy] [InnerProductSpace ℝ Energy] [CompleteSpace Energy] (left right test : Energy →L[ℝ] Energy) (leftGap rightGap : ℝ), IsSelfAdjoint left → IsSelfAdjoint right → (∀ vector : Energy, leftGap * ‖vector‖ ^ 2 ≤ inner ℝ (left vector) vector) → (∀ vector : Energy, rightGap * ‖vector‖ ^ 2 ≤ inner ℝ (right vector) vector) → (leftGap + rightGap) * ‖test‖ ≤ ‖left * test + test * right‖

end Cartan.Spec
