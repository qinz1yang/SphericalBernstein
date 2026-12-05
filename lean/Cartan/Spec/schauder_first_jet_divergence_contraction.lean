import Cartan.Defs
import Cartan.Lib.PhysicalSchauderLinearJets

namespace Cartan.Spec

/-- At a C² graph point, the chain rule expands the divergence of a differentiable flux composed with the first jet. Subtracting the base and height terms leaves the slope derivative contracted against the coordinate Hessian. -/
def schauder_first_jet_divergence_contraction : Prop :=
  ∀ (dim : ℕ) (flux : Cartan.DivergenceJets.Jet dim → Cartan.Vec dim) (source : Cartan.DivergenceJets.Jet dim → ℝ) (graph : Cartan.Vec dim → ℝ) (point : Cartan.Vec dim), ContDiffAt ℝ 2 graph point → DifferentiableAt ℝ flux (Cartan.DivergenceJets.firstJet graph point) → Cartan.DivergenceJets.divergence flux graph point = source (Cartan.DivergenceJets.firstJet graph point) → Cartan.PhysicalSchauderLinearJets.contraction (Cartan.DivergenceJets.slopeDerivative flux (Cartan.DivergenceJets.firstJet graph point)) graph point = Cartan.PhysicalSchauderLinearJets.forcing flux source (Cartan.DivergenceJets.firstJet graph point)

end Cartan.Spec
