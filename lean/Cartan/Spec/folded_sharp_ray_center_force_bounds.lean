import Cartan.Defs
import Cartan.Lib.FoldedSharpParallelRayLaws

namespace Cartan.Spec

/-- Compact force conversion bounds the value and product gradient of every continuously differentiable extension of the center trace with the stated ray values, throughout the prepared unit tube. -/
def folded_sharp_ray_center_force_bounds : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.compactForceBounds moving param → Cartan.Folded.BufferedTube moving param → Cartan.Folded.CylinderBounds moving param → Cartan.SharpContinuation.FineCenters moving dim (fun rows _ => let sectionMap := Cartan.Folded.roundSection moving rows; ∀ (height : Cartan.Field ℝ) (graph : Cartan.AngularCylinder.LevelGraph 6), Cartan.FoldedSharpLevelCoordinates.Presentation param sectionMap height graph → ∀ centerTrace : Cartan.AngularCylinder.Point 6 → ℝ, ContDiffOn ℝ 1 centerTrace graph.tube → Cartan.FoldedSharpParallelRayLaws.CenterOnRays param sectionMap graph centerTrace → ∀ point ∈ graph.tube, ‖point.2‖ = 1 → |centerTrace point| ≤ 1 / 2 ^ 30 ∧ Cartan.AngularCylinder.length (Cartan.AngularCylinder.grad centerTrace point) ≤ 1 / 128)

end Cartan.Spec
