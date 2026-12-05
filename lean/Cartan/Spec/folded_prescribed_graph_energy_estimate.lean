import Cartan.Defs
import Cartan.Lib.FoldedSharpContinuation

namespace Cartan.Spec

/-- The prepared prescription has volume-density derivative at most 1/65536 in center mass. Integrating the forced equation along the segment from zero bounds the energy norm of each closed-gate solution by 94 times ten to the minus fifteen. -/
def folded_prescribed_graph_energy_estimate : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.compactForceBounds moving param → Cartan.Folded.BufferedTube moving param → Cartan.Folded.CylinderBounds moving param → Cartan.SharpContinuation.FineCenters moving dim (fun rows force => let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.SharpContinuation.SmallVolumeDerivative dim sectionMap force ∧ (Cartan.SharpContinuation.HessianBounds param sectionMap → Cartan.SharpContinuation.OnClosedGate dim sectionMap force (fun height => Cartan.SharpContinuation.energySq param sectionMap height ≤ (94 / 10 ^ 15) ^ 2)))

end Cartan.Spec
