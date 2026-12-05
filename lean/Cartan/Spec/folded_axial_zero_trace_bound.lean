import Cartan.Defs
import Cartan.Lib.FoldedAxialBarrierContact

namespace Cartan.Spec

/-- The scalar force margin on the fitted center transfers to the normalized zero-graph contact trace throughout the prepared axial collar. -/
def folded_axial_zero_trace_bound : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.compactForceBounds moving param → Cartan.Folded.BufferedTube moving param → Cartan.Folded.CylinderBounds moving param → Cartan.SharpContinuation.FineCenters moving dim (fun rows _ => let trace := Cartan.contactTrace (Cartan.Folded.sectionSlice (Cartan.Folded.roundSection moving rows)) param; ∀ logq label, Cartan.FoldedAxialBarrierContact.regular logq label → |trace 0 logq label| ≤ 1 / 2 ^ 30)

end Cartan.Spec
