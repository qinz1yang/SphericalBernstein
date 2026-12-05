import Cartan.Defs
import Cartan.Lib.FoldedSharpTubeLevelChart
import Cartan.Lib.FoldedCenterPreparation

namespace Cartan.Spec

/-- On any regular rotated ray at either signed time, the cylinder gradient length of every continuously differentiable representative equals the inverse Gram length of the chart differential. -/
def folded_level_regular_ray_dual_readout : Prop :=
  ∀ (moving : Cartan.MovingData) (param : ℝ), 0 < param → Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ (height : Cartan.Field ℝ) (graph : Cartan.AngularCylinder.LevelGraph 6), Cartan.FoldedSharpLevelCoordinates.Presentation param sectionMap height graph → ∀ quotient : Cartan.AngularCylinder.Point 6 → ℝ, ContDiffOn ℝ 1 quotient graph.tube → Cartan.FoldedSharpParallelRayLaws.LevelOnRegularRays param sectionMap quotient → ∀ logq label : ℝ, |label| ∈ Set.Ioo (0 : ℝ) (Real.pi / 6) → ∀ amplitude : ℝ, |amplitude| < 1 / 2 ^ 22 → ∀ (rotation : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (time : ℝ), |time| = Cartan.AngularCylinder.stripTime param (Real.exp logq) → let point : Cartan.AngularCylinder.Point 6 := (time, Cartan.FoldedSharpLevelCoordinates.orbitRay sectionMap rotation logq label amplitude); Cartan.AngularCylinder.length (Cartan.AngularCylinder.grad quotient point) = Cartan.FoldedSharpTubeLevelChart.dualLength (Cartan.Folded.sectionSlice sectionMap) param logq label amplitude

end Cartan.Spec
