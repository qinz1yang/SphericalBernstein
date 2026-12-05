import Cartan.Defs
import Cartan.Lib.RoundJacobiSchauderCharts

namespace Cartan.Spec

/-- Uniform order-two Hölder bounds on the inner chart balls control the given collar norm through its cutoff and foot map. -/
def round_collar_chart_jet_reconstruction : Prop :=
  ∀ (dim : ℕ) (surface : Set (Cartan.Sphere (dim + 5))) (collar : Cartan.SignedNormalHolderChart.Collar dim surface) (atlas : Cartan.RoundJacobiSchauderCharts.GraphAtlas dim surface), ∃ constant : ℝ, 0 < constant ∧ ∀ (height : collar.sections 2) (bound : ℝ), 0 ≤ bound → (∀ index, Cartan.EllipticRegularity.HolderJetBound (Cartan.RoundJacobiSchauderCharts.ball (dim + 4) 1) 2 (1 / 8) bound (collar.rep height ∘ atlas.chart index)) → ‖height‖ ≤ constant * bound

end Cartan.Spec
