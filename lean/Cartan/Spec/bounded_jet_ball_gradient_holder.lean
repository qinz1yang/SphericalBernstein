import Cartan.Defs
import Cartan.Lib.PhysicalSlopeCharts

namespace Cartan.Spec

/-- Bounded first jets of a classical C² scalar solution of a uniformly elliptic divergence equation on the ball of radius three give uniform first derivative Hölder bounds on the unit ball. -/
def bounded_jet_ball_gradient_holder : Prop :=
  ∀ (dim : ℕ), 1 < dim → ∀ heightBound slopeBound lower cap : ℝ, 0 ≤ heightBound → 0 ≤ slopeBound → 0 < lower → 0 ≤ cap → ∃ exponent constant : ℝ, 0 < exponent ∧ exponent ≤ 1 ∧ 0 ≤ constant ∧ ∀ (areaFlux : Cartan.DivergenceJets.Jet dim → Cartan.Vec dim) (areaSource : Cartan.DivergenceJets.Jet dim → ℝ) (trace : Cartan.Vec dim → ℝ), Cartan.PhysicalSlopeCharts.BoundsOnBox heightBound slopeBound lower cap areaFlux areaSource → ContDiffOn ℝ 2 trace (Metric.ball 0 3) → Cartan.PhysicalSlopeCharts.TraceInBox heightBound slopeBound trace → (∀ base ∈ Metric.ball (0 : Cartan.Vec dim) 3, Cartan.DivergenceJets.divergence areaFlux trace base = areaSource (Cartan.DivergenceJets.firstJet trace base)) → Cartan.EllipticRegularity.HolderJetBound (Metric.ball 0 1) 1 exponent constant trace

end Cartan.Spec
