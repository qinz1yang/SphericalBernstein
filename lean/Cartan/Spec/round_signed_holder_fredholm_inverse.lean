import Cartan.Defs
import Cartan.Lib.SignedNormalHolderChart
import Cartan.Lib.FoldedGateNormalChart
import Cartan.Lib.FoldedCenterPreparation

namespace Cartan.Spec

/-- An operator realizing the forced signed Jacobi action is a bounded inverse once its collar kernel is trivial, by the compact weak Fredholm argument and the finite-chart Schauder estimate. -/
def round_signed_holder_fredholm_inverse : Prop :=
  ∀ (dim : ℕ) (surface : Set (Cartan.Sphere (dim + 5))) (normal : Cartan.Vec (dim + 6) → Cartan.Vec (dim + 6)) (force : Cartan.Vec (dim + 6) → ℝ) (time : unitInterval), Cartan.FoldedGateNormalChart.SignedHypersurface dim surface normal → Cartan.FoldedCenterPreparation.SignedForce dim force → ∀ (collar : Cartan.SignedNormalHolderChart.Collar dim surface) (operator : collar.sections 2 →L[ℝ] collar.sections 0), Cartan.SignedNormalHolderChart.JacobiAction collar normal force time operator → (∀ height : collar.sections 2, operator height = 0 → height = 0) → operator.IsInvertible

end Cartan.Spec
