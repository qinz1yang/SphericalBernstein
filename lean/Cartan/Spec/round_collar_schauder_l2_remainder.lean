import Cartan.Defs
import Cartan.Lib.SignedNormalHolderChart
import Cartan.Lib.RoundSurfaceL2

namespace Cartan.Spec

/-- On a compact regular surface, an order-two estimate with a supremum remainder yields one with a surface L² remainder. The constant is uniform over smooth collar heights. -/
def round_collar_schauder_l2_remainder : Prop :=
  ∀ (dim : ℕ) (surface : Set (Cartan.Sphere (dim + 5))), Cartan.Round.ClosedSurface (dim + 4) surface → ∀ (collar : Cartan.SignedNormalHolderChart.Collar dim surface) (operator : collar.sections 2 →L[ℝ] collar.sections 0) (constant : ℝ), 0 < constant → (∀ (height : collar.sections 2) (bound : ℝ), ContDiff ℝ Cartan.Round.smoothOrder (collar.rep height) → (∀ point ∈ Cartan.Round.inSpace surface, |collar.rep height point| ≤ bound) → ‖height‖ ≤ constant * (‖operator height‖ + bound)) → ∃ improved : ℝ, 0 ≤ improved ∧ ∀ height : collar.sections 2, ContDiff ℝ Cartan.Round.smoothOrder (collar.rep height) → ‖height‖ ≤ improved * (‖operator height‖ + Cartan.RoundSurfaceL2.traceNorm surface (collar.rep height))

end Cartan.Spec
