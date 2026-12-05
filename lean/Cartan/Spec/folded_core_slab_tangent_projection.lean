import Cartan.Defs
import Cartan.Lib.FoldedCoreSlabModel

namespace Cartan.Spec

/-- The center first-derivative gate for a smooth signed height on a prepared center gives positive oriented normal pairing and intrinsic slope at most one sixteenth on the buffered graph. -/
def folded_core_slab_tangent_projection : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → Cartan.Folded.CylinderBounds moving param → Cartan.SharpContinuation.FineCenters moving dim (fun rows _ => let sectionMap := Cartan.Folded.roundSection moving rows; ∀ height : Cartan.Field ℝ, Cartan.SharpContinuation.ChamberSmooth height → (∀ logq label, label ∈ Cartan.SharpContinuation.labels → height logq (-label) = -height logq label) → Cartan.SharpContinuation.ClosedJet param sectionMap height → ∀ graph : Cartan.AngularCylinder.LevelGraph 6, Cartan.FoldedCoreSlab.Presents param sectionMap height graph → ∀ point ∈ Cartan.FoldedCoreSlab.bufferCarrier param graph, graph.positivePairing point ∧ graph.slope point ≤ 1 / 16)

end Cartan.Spec
