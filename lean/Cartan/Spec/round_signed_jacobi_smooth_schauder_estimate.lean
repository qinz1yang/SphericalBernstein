import Cartan.Defs
import Cartan.Lib.SignedNormalHolderChart

namespace Cartan.Spec

/-- The finite-chart interior Schauder estimate at exponent 1/8 bounds the order-two collar norm of a smooth height by its Jacobi load norm and a uniform bound on its trace. -/
def round_signed_jacobi_smooth_schauder_estimate : Prop :=
  ∀ (dim : ℕ) (surface : Set (Cartan.Sphere (dim + 5))) (normal : Cartan.Vec (dim + 6) → Cartan.Vec (dim + 6)) (force : Cartan.Vec (dim + 6) → ℝ) (time : unitInterval), Cartan.FoldedGateNormalChart.SignedHypersurface dim surface normal → Cartan.FoldedCenterPreparation.SignedForce dim force → ∀ (collar : Cartan.SignedNormalHolderChart.Collar dim surface) (operator : collar.sections 2 →L[ℝ] collar.sections 0), Cartan.SignedNormalHolderChart.JacobiAction collar normal force time operator → ∃ constant : ℝ, 0 < constant ∧ ∀ (height : collar.sections 2) (bound : ℝ), ContDiff ℝ Cartan.Round.smoothOrder (collar.rep height) → (∀ point ∈ Cartan.Round.inSpace surface, |collar.rep height point| ≤ bound) → ‖height‖ ≤ constant * (‖operator height‖ + bound)

end Cartan.Spec
