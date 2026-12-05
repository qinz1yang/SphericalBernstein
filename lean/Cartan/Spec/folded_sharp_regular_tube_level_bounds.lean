import Cartan.Defs
import Cartan.Lib.FoldedSharpParallelRayLaws

namespace Cartan.Spec

/-- The fitted value and dual metric differential bounds for the tube coefficient persist on the prepared tube with ceilings 97 and 24001, for every continuously differentiable representative of the regular ray values. -/
def folded_sharp_regular_tube_level_bounds : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → Cartan.Folded.CylinderBounds moving param → Cartan.SharpContinuation.FineCenters moving dim (fun rows _ => let sectionMap := Cartan.Folded.roundSection moving rows; ∀ (height : Cartan.Field ℝ) (graph : Cartan.AngularCylinder.LevelGraph 6), Cartan.FoldedSharpLevelCoordinates.Presentation param sectionMap height graph → ∀ quotient : Cartan.AngularCylinder.Point 6 → ℝ, ContDiffOn ℝ 1 quotient graph.tube → Cartan.FoldedSharpParallelRayLaws.LevelOnRegularRays param sectionMap quotient → ∀ point ∈ graph.tube, ‖point.2‖ = 1 → |quotient point| ≤ 97 ∧ Cartan.AngularCylinder.length (Cartan.AngularCylinder.grad quotient point) ≤ 24001)

end Cartan.Spec
