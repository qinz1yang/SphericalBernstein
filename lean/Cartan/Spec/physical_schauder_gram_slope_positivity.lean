import Cartan.Defs
import Cartan.Lib.PhysicalSchauderLinearJets

namespace Cartan.Spec

/-- At a full-rank chart ray, the slope derivative of the physical flux is symmetric and strictly positive on every nonzero direction. The base-point correction to the flux has zero slope derivative. -/
def physical_schauder_gram_slope_positivity : Prop :=
  ∀ (dim amb : ℕ) (chart : Cartan.Vec dim → Cartan.Vec amb) (normal : Cartan.Vec amb → Cartan.Vec amb) (time : ℝ) (jet : Cartan.DivergenceJets.Jet dim), Cartan.PhysicalSchauderLinearJets.rankAt chart normal jet.1 jet.2.1 → let coeff := Cartan.DivergenceJets.slopeDerivative (Cartan.PhysicalSchauderAtlas.flux chart normal time) jet; (∀ left right, inner ℝ (coeff left) right = inner ℝ left (coeff right)) ∧ ∀ vec ≠ 0, 0 < inner ℝ (coeff vec) vec

end Cartan.Spec
