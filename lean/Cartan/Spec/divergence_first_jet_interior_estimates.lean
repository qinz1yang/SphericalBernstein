import Cartan.Defs
import Cartan.Lib.PhysicalDivergenceJets

namespace Cartan.Spec

/-- A classical C³ scalar solution of a smooth uniformly elliptic divergence equation in dimension greater than two is smooth. A common first-jet bound, ellipticity constants and coefficient bounds on a neighborhood of the jets give a common bound of each fixed derivative order on every smaller ball. -/
def divergence_first_jet_interior_estimates : Prop :=
  ∀ (dim : ℕ), 2 < dim → ∀ (center : Cartan.DivergenceJets.Space dim) (innerRadius outerRadius firstBound buffer lower upper : ℝ) (bounds : ℕ → ℝ), 0 < innerRadius → innerRadius < outerRadius → 0 ≤ firstBound → 0 < buffer → 0 < lower → lower ≤ upper → ∀ order : ℕ, ∃ constant : ℝ, 0 ≤ constant ∧ ∀ (flux : Cartan.DivergenceJets.Jet dim → Cartan.DivergenceJets.Space dim) (source : Cartan.DivergenceJets.Jet dim → ℝ) (graph : Cartan.DivergenceJets.Space dim → ℝ), Cartan.DivergenceJets.ControlledEquation (Metric.ball center outerRadius) firstBound buffer lower upper bounds flux source graph → ContDiffOn ℝ Cartan.DivergenceJets.smoothOrder graph (Metric.ball center outerRadius) ∧ ∀ point ∈ Metric.ball center innerRadius, ‖iteratedFDeriv ℝ order graph point‖ ≤ constant

end Cartan.Spec
