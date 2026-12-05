import Cartan.Defs
import Mathlib.Analysis.InnerProductSpace.Adjoint

namespace Cartan.Spec

/-- For two commuting operator-sign pairs with self-adjoint involutive signs, the Sylvester expression of the sign difference has norm at most twice the perturbation norm. -/
def spectral_sign_difference_sylvester_residual : Prop :=
  ∀ (Energy : Type) [NormedAddCommGroup Energy] [InnerProductSpace ℝ Energy] [CompleteSpace Energy] (original perturbed originalSign perturbedSign : Energy →L[ℝ] Energy), IsSelfAdjoint originalSign → originalSign * originalSign = 1 → Commute originalSign original → IsSelfAdjoint perturbedSign → perturbedSign * perturbedSign = 1 → Commute perturbedSign perturbed → ‖(perturbedSign * perturbed) * (originalSign - perturbedSign) + (originalSign - perturbedSign) * (originalSign * original)‖ ≤ 2 * ‖perturbed - original‖

end Cartan.Spec
