import Cartan.Defs
import Cartan.Lib.SignedNormalHolderChart

namespace Cartan.Spec

/-- A small signed Hölder height solving the prescribed graph equation is smooth in every surface chart. The fixed cutoff extension is then smooth on the entire ambient space. -/
def round_signed_holder_graph_bootstrap : Prop :=
  ∀ (dim : ℕ) (surface : Set (Cartan.Sphere (dim + 5))) (normal : Cartan.Vec (dim + 6) → Cartan.Vec (dim + 6)) (force : Cartan.Vec (dim + 6) → ℝ), Cartan.FoldedGateNormalChart.SignedHypersurface dim surface normal → Cartan.FoldedCenterPreparation.SignedForce dim force → ∀ collar : Cartan.SignedNormalHolderChart.Collar dim surface, ∃ radius : ℝ, 0 < radius ∧ ∀ (next : unitInterval) (height : collar.sections 2), ‖height‖ < radius → Cartan.FoldedGateNormalChart.SignedEquation dim surface normal force next (collar.rep height) → ContDiff ℝ Cartan.Round.smoothOrder (collar.rep height)

end Cartan.Spec
