import Cartan.Defs
import Cartan.Lib.SignedNormalHolderChart
import Cartan.Lib.RoundSurfaceL2

namespace Cartan.Spec

/-- Trivial collar kernel gives a smooth signed solution for every smooth signed load. Its surface L² norm is bounded by a fixed constant times the load norm. -/
def round_signed_jacobi_smooth_load_l2_solve : Prop :=
  ∀ (dim : ℕ) (surface : Set (Cartan.Sphere (dim + 5))) (normal : Cartan.Vec (dim + 6) → Cartan.Vec (dim + 6)) (force : Cartan.Vec (dim + 6) → ℝ) (time : unitInterval), Cartan.FoldedGateNormalChart.SignedHypersurface dim surface normal → Cartan.FoldedCenterPreparation.SignedForce dim force → ∀ (collar : Cartan.SignedNormalHolderChart.Collar dim surface) (operator : collar.sections 2 →L[ℝ] collar.sections 0), Cartan.SignedNormalHolderChart.JacobiAction collar normal force time operator → (∀ height : collar.sections 2, operator height = 0 → height = 0) → ∃ constant : ℝ, 0 ≤ constant ∧ ∀ load : collar.sections 0, ContDiff ℝ Cartan.Round.smoothOrder (collar.rep load) → ∃ height : collar.sections 2, ContDiff ℝ Cartan.Round.smoothOrder (collar.rep height) ∧ operator height = load ∧ Cartan.RoundSurfaceL2.traceNorm surface (collar.rep height) ≤ constant * ‖load‖

end Cartan.Spec
