import Cartan.Defs
import Cartan.Lib.FoldedSharpTubeLevelChart
import Cartan.Lib.FoldedCenterPreparation

namespace Cartan.Spec

/-- Every unit point of the presented open tube lies in the closure of the regular signed ray samples, including points at focal labels, at the seam, and at time zero. -/
def folded_unit_tube_regular_ray_closure : Prop :=
  ∀ (moving : Cartan.MovingData) (param : ℝ), 0 < param → Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ (height : Cartan.Field ℝ) (graph : Cartan.AngularCylinder.LevelGraph 6), Cartan.FoldedSharpLevelCoordinates.Presentation param sectionMap height graph → ∀ point ∈ graph.tube, ‖point.2‖ = 1 → point ∈ closure (Cartan.FoldedSharpTubeLevelChart.regularSites param sectionMap)

end Cartan.Spec
