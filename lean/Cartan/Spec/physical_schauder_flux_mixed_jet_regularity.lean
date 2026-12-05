import Cartan.Defs
import Cartan.Lib.PhysicalSchauderLinearJets

namespace Cartan.Spec

/-- On the open jet region where the chart rays have full rank, the flux is differentiable in its jet. The slope coefficient and the residual after removing the Hessian term are jointly C¹ in time and the jet. -/
def physical_schauder_flux_mixed_jet_regularity : Prop :=
  ∀ (dim amb : ℕ) (chart : Cartan.Vec dim → Cartan.Vec amb) (normal : Cartan.Vec amb → Cartan.Vec amb), ContDiffOn ℝ 4 chart (Cartan.PhysicalSchauderAtlas.ball dim 3) → ContDiffOn ℝ 3 (normal ∘ chart) (Cartan.PhysicalSchauderAtlas.ball dim 3) → (∀ jet ∈ Cartan.PhysicalSchauderLinearJets.openJets dim, Cartan.PhysicalSchauderLinearJets.rankAt chart normal jet.1 jet.2.1) → (∀ (time : ℝ) jet, jet ∈ Cartan.PhysicalSchauderLinearJets.openJets dim → DifferentiableAt ℝ (Cartan.PhysicalSchauderAtlas.flux chart normal time) jet) ∧ ContDiffOn ℝ 1 (fun pair : ℝ × Cartan.DivergenceJets.Jet dim => Cartan.DivergenceJets.slopeDerivative (Cartan.PhysicalSchauderAtlas.flux chart normal pair.1) pair.2) (Set.univ ×ˢ Cartan.PhysicalSchauderLinearJets.openJets dim) ∧ ContDiffOn ℝ 1 (fun pair : ℝ × Cartan.DivergenceJets.Jet dim => Cartan.PhysicalSchauderLinearJets.forcing (Cartan.PhysicalSchauderAtlas.flux chart normal pair.1) (Cartan.PhysicalSchauderAtlas.source chart normal pair.1) pair.2) (Set.univ ×ˢ Cartan.PhysicalSchauderLinearJets.openJets dim)

end Cartan.Spec
