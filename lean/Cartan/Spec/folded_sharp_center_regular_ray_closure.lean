import Cartan.Defs
import Cartan.Lib.FoldedSharpCenterForceCoordinates

namespace Cartan.Spec

/-- Closed value and gradient inequalities on the signed regular rays of a presented tube extend to every unit tube point, including the chamber walls, seam, and time zero. -/
def folded_sharp_center_regular_ray_closure : Prop :=
  ∀ (moving : Cartan.MovingData) (param : ℝ), 0 < param → Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ (height : Cartan.Field ℝ) (graph : Cartan.AngularCylinder.LevelGraph 6), Cartan.FoldedSharpLevelCoordinates.Presentation param sectionMap height graph → ∀ (field : Cartan.AngularCylinder.Point 6 → ℝ) (valueBound slopeBound : ℝ), ContDiffOn ℝ 1 field graph.tube → Cartan.FoldedSharpCenterForceCoordinates.OnRegularRays param sectionMap (fun _ _ _ point => |field point| ≤ valueBound ∧ Cartan.AngularCylinder.length (Cartan.AngularCylinder.grad field point) ≤ slopeBound) → ∀ point ∈ graph.tube, ‖point.2‖ = 1 → |field point| ≤ valueBound ∧ Cartan.AngularCylinder.length (Cartan.AngularCylinder.grad field point) ≤ slopeBound

end Cartan.Spec
