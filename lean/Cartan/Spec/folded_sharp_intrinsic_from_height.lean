import Cartan.Defs
import Cartan.Lib.FoldedSharpStripEstimates

namespace Cartan.Spec

/-- A prescribed graph with the uniform height supplied by the core and ends satisfies the intrinsic gradient bound 825 divided by ten to the eighth power in its own product-cylinder metric. -/
def folded_sharp_intrinsic_from_height : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.compactForceBounds moving param → Cartan.Folded.BufferedTube moving param → Cartan.Folded.CylinderBounds moving param → Cartan.SharpContinuation.FineCenters moving dim (fun rows force => let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.SharpContinuation.SmallVolumeDerivative dim sectionMap force → Cartan.SharpContinuation.OnClosedGate dim sectionMap force (fun height => (∀ logq label, label ∈ Cartan.SharpContinuation.labels → |height logq label| ≤ 182 / 10 ^ 10) → Cartan.FoldedSharpStripEstimates.GraphSlopeLE param sectionMap height (825 / 10 ^ 8)))

end Cartan.Spec
