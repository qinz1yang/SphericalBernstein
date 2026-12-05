import Cartan.Defs
import Cartan.Lib.FoldedSharpDistanceCharts

namespace Cartan.Spec

/-- The signed regular rays accumulate at every unit point of a prepared presented tube, including the seam, both walls and time zero. -/
def folded_sharp_presented_regular_rays_dense : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → Cartan.SharpContinuation.FineCenters moving dim (fun rows _ => let sectionMap := Cartan.Folded.roundSection moving rows; ∀ (height : Cartan.Field ℝ) (graph : Cartan.AngularCylinder.LevelGraph 6), Cartan.FoldedSharpLevelCoordinates.Presentation param sectionMap height graph → ∀ point ∈ graph.tube, ‖point.2‖ = 1 → point ∈ closure (Cartan.FoldedSharpDistanceCharts.regularRays param sectionMap))

end Cartan.Spec
