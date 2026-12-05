import Cartan.Defs
import Cartan.Lib.FoldedSharpLevelCoordinates

namespace Cartan.Spec

/-- The presented distance on the prepared unit tube has gradient length at most 1.301, Hessian operator norm at most 12.01 and third covariant derivative norm at most 1537 in the sense of the cylinder tests. -/
def folded_sharp_presented_distance_tensors : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → Cartan.Folded.CylinderBounds moving param → Cartan.SharpContinuation.FineCenters moving dim (fun rows _ => let sectionMap := Cartan.Folded.roundSection moving rows; ∀ (height : Cartan.Field ℝ) (graph : Cartan.AngularCylinder.LevelGraph 6), Cartan.FoldedSharpLevelCoordinates.Presentation param sectionMap height graph → ∀ point ∈ graph.tube, ‖point.2‖ = 1 → Cartan.AngularCylinder.length (Cartan.AngularCylinder.grad graph.distance point) ≤ 1301 / 1000 ∧ Cartan.AngularCylinder.hessianBound graph.distance point (1201 / 100) ∧ Cartan.AngularCylinder.thirdBound graph.distance point 1537)

end Cartan.Spec
