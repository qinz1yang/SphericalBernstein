import Cartan.Defs
import Cartan.Lib.FoldedBindingBarrierComparison

namespace Cartan.Spec

/-- Bound the solution's contact trace increment on the open binding chamber by converting the physical trace equation and integrating the small volume derivative in height. -/
def folded_binding_solution_contact_residual : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.compactForceBounds moving param → Cartan.Folded.BufferedTube moving param → Cartan.Folded.CylinderBounds moving param → Cartan.SharpContinuation.FineCenters moving dim (fun rows force => let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.SharpContinuation.SmallVolumeDerivative dim sectionMap force → Cartan.SharpContinuation.OnClosedGate dim sectionMap force (fun height => ∀ logq label, 11 ≤ Real.exp logq → label ∈ Set.Ioo 0 (Real.pi / 6) → |Cartan.FoldedBindingBarrierComparison.increment dim sectionMap height logq label| ≤ (3 / 4) * (2 / 2 ^ 30)))

end Cartan.Spec
