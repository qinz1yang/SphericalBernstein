import Cartan.Defs
import Cartan.Lib.FoldedSharpParallelRayLaws

namespace Cartan.Spec

/-- The zero-amplitude parallel trace admits a continuously differentiable ambient extension that is constant along every signed-time normal orbit ray. -/
def folded_sharp_ray_center_extension : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → Cartan.Folded.CylinderBounds moving param → Cartan.SharpContinuation.FineCenters moving dim (fun rows _ => let sectionMap := Cartan.Folded.roundSection moving rows; ∀ (height : Cartan.Field ℝ) (graph : Cartan.AngularCylinder.LevelGraph 6), Cartan.FoldedSharpLevelCoordinates.Presentation param sectionMap height graph → ∃ centerTrace : Cartan.AngularCylinder.Point 6 → ℝ, ContDiffOn ℝ 1 centerTrace graph.tube ∧ Cartan.FoldedSharpParallelRayLaws.CenterOnRays param sectionMap graph centerTrace)

end Cartan.Spec
