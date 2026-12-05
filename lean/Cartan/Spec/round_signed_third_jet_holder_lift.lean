import Cartan.Defs
import Cartan.Lib.SignedNormalHolderChart

namespace Cartan.Spec

/-- For any prescribed positive Hölder norm radius, sufficiently small ambient jets through order three along the surface put the signed restriction inside that norm ball. This applies to any smooth ambient representative. -/
def round_signed_third_jet_holder_lift : Prop :=
  ∀ (dim : ℕ) (surface : Set (Cartan.Sphere (dim + 5))), Cartan.invariant surface → Cartan.sigma '' surface = surface → ∀ (collar : Cartan.SignedNormalHolderChart.Collar dim surface) (cap : ℝ), 0 < cap → ∃ radius : ℝ, 0 < radius ∧ ∀ offset : Cartan.Vec (dim + 6) → ℝ, ContDiff ℝ Cartan.Round.smoothOrder offset → Cartan.FoldedGateNormalChart.SignedOn dim surface offset → Cartan.FoldedGateNormalChart.SmallJet dim surface 3 radius offset → ∃ height : collar.sections 2, ‖height‖ < cap ∧ Set.EqOn offset (collar.rep height) (Cartan.Round.inSpace surface)

end Cartan.Spec
