import Cartan.Defs
import Cartan.Lib.PhysicalDivergenceJets
import Cartan.Lib.EllipticInteriorRegularity
import Cartan.Spec.linear_divergence_form_interior_holder

namespace Cartan.Spec

/-- Given the linear De Giorgi–Nash estimate, a controlled solution of the divergence equation on a ball has a common C^{1,α} bound on every smaller concentric ball (C¹, value and first derivative bounded, first derivative α-Hölder), with α in (0,1] and the constant chosen before the flux, source and graph. -/
def divergence_jets_gradient_holder : Prop :=
  Cartan.Spec.linear_divergence_form_interior_holder → ∀ (dim : ℕ), 2 < dim → ∀ (center : Cartan.DivergenceJets.Space dim) (innerRadius outerRadius firstBound buffer lower upper : ℝ) (bounds : ℕ → ℝ), 0 < innerRadius → innerRadius < outerRadius → 0 ≤ firstBound → 0 < buffer → 0 < lower → lower ≤ upper → ∃ exponent constant : ℝ, 0 < exponent ∧ exponent ≤ 1 ∧ 0 ≤ constant ∧ ∀ (flux : Cartan.DivergenceJets.Jet dim → Cartan.DivergenceJets.Space dim) (source : Cartan.DivergenceJets.Jet dim → ℝ) (graph : Cartan.DivergenceJets.Space dim → ℝ), Cartan.DivergenceJets.ControlledEquation (Metric.ball center outerRadius) firstBound buffer lower upper bounds flux source graph → Cartan.EllipticRegularity.HolderJetBound (Metric.ball center innerRadius) 1 exponent constant graph

end Cartan.Spec
