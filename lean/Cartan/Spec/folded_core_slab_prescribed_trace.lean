import Cartan.Defs
import Cartan.Lib.FoldedCoreSlabModel

namespace Cartan.Spec

/-- The physical prescribed trace equation and the prepared force margin bound the absolute weighted cylinder mean of the solution graph by the force ceiling on the buffer. -/
def folded_core_slab_prescribed_trace : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.compactForceBounds moving param → Cartan.Folded.BufferedTube moving param → Cartan.Folded.CylinderBounds moving param → Cartan.SharpContinuation.FineCenters moving dim (fun rows force => let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.SharpContinuation.SmallVolumeDerivative dim sectionMap force → Cartan.SharpContinuation.OnClosedGate dim sectionMap force (fun height => ∀ graph : Cartan.AngularCylinder.LevelGraph 6, Cartan.FoldedCoreSlab.Presents param sectionMap height graph → ∀ point ∈ Cartan.FoldedCoreSlab.bufferCarrier param graph, |Cartan.AngularCylinder.weightedMean (Cartan.AngularCylinder.radialDrift param) graph.defining point| ≤ 1 / 2 ^ 30))

end Cartan.Spec
