import Cartan.Defs
import Cartan.Lib.FoldedCoreSlabModel

namespace Cartan.Spec

/-- The signed distance of the prepared angular tube has gradient length at most 1301/1000 and Hessian operator norm at most 1201/100 on the buffered height gate, including the focal orbits. -/
def folded_core_slab_distance_tensor : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → Cartan.Folded.CylinderBounds moving param → Cartan.SharpContinuation.FineCenters moving dim (fun rows _ => let sectionMap := Cartan.Folded.roundSection moving rows; ∀ height : Cartan.Field ℝ, (∀ logq label, label ∈ Cartan.SharpContinuation.labels → |height logq label| ≤ 1 / 2 ^ 23) → ∀ graph : Cartan.AngularCylinder.LevelGraph 6, Cartan.FoldedCoreSlab.Presents param sectionMap height graph → ∀ point ∈ Cartan.FoldedCoreSlab.bufferCarrier param graph, Cartan.AngularCylinder.length (Cartan.AngularCylinder.grad graph.distance point) ≤ 1301 / 1000 ∧ Cartan.AngularCylinder.hessianBound graph.distance point (1201 / 100))

end Cartan.Spec
