import Cartan.Defs
import Cartan.Lib.FoldedCoreSlabModel

namespace Cartan.Spec

/-- The center force margin and the parallel trace divided difference bound the absolute weighted parallel trace by the force ceiling plus 97 times the absolute offset. -/
def folded_core_slab_parallel_trace : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.compactForceBounds moving param → Cartan.Folded.BufferedTube moving param → Cartan.Folded.CylinderBounds moving param → Cartan.SharpContinuation.FineCenters moving dim (fun rows _ => let sectionMap := Cartan.Folded.roundSection moving rows; ∀ height : Cartan.Field ℝ, (∀ logq label, label ∈ Cartan.SharpContinuation.labels → |height logq label| ≤ 1 / 2 ^ 23) → ∀ graph : Cartan.AngularCylinder.LevelGraph 6, Cartan.FoldedCoreSlab.Presents param sectionMap height graph → ∀ point ∈ Cartan.FoldedCoreSlab.bufferCarrier param graph, |Cartan.AngularCylinder.parallelTrace (Cartan.AngularCylinder.radialDrift param) graph.distance point| ≤ 1 / 2 ^ 30 + 97 * |graph.distance point|)

end Cartan.Spec
