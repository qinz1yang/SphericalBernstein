import Cartan.Defs
import Cartan.Lib.FoldedAxialBarrierContact

namespace Cartan.Spec

/-- Given the zero-graph bound, the prescribed physical trace equation bounds the graph's normalized trace increment by the same constant. Use the uniform value bound for the angular volume error of a prepared force. -/
def folded_axial_prescribed_trace_residual : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → Cartan.Folded.CylinderBounds moving param → Cartan.SharpContinuation.FineCenters moving dim (fun rows force => let sectionMap := Cartan.Folded.roundSection moving rows; let trace := Cartan.contactTrace (Cartan.Folded.sectionSlice sectionMap) param; (∀ logq label, Cartan.FoldedAxialBarrierContact.regular logq label → |trace 0 logq label| ≤ 1 / 2 ^ 30) → Cartan.SharpContinuation.OnClosedGate dim sectionMap force (fun height => ∀ logq label, Cartan.FoldedAxialBarrierContact.regular logq label → |trace height logq label - trace 0 logq label| ≤ 1 / 2 ^ 30))

end Cartan.Spec
