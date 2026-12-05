import Cartan.Defs
import Cartan.Lib.FoldedSharpParallelRayLaws

namespace Cartan.Spec

/-- The meridian tube coefficient on the two open half chambers lifts to a continuously differentiable ambient scalar across zero offset, repeated eigenvalues and the axial face. -/
def folded_sharp_regular_tube_level_extension : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → Cartan.Folded.CylinderBounds moving param → Cartan.SharpContinuation.FineCenters moving dim (fun rows _ => let sectionMap := Cartan.Folded.roundSection moving rows; ∀ (height : Cartan.Field ℝ) (graph : Cartan.AngularCylinder.LevelGraph 6), Cartan.FoldedSharpLevelCoordinates.Presentation param sectionMap height graph → ∃ quotient : Cartan.AngularCylinder.Point 6 → ℝ, ContDiffOn ℝ 1 quotient graph.tube ∧ Cartan.FoldedSharpParallelRayLaws.LevelOnRegularRays param sectionMap quotient)

end Cartan.Spec
