import Cartan.Defs
import Cartan.Lib.FoldedSharpLevelCoordinates

namespace Cartan.Spec

/-- Pull the intrinsic slope inequality back along the regular graph meridian. The time component of a log-radius velocity is divided by timeRate, and the angular component differentiates the moving height as well as the parallel slice. -/
def folded_sharp_level_meridian_readout : Prop :=
  ∀ (param : ℝ), 0 < param → ∀ (sectionMap : Cartan.Field (Cartan.Vec 4)) (height : Cartan.Field ℝ) (graph : Cartan.AngularCylinder.LevelGraph 6), Cartan.FoldedSharpLevelCoordinates.Presentation param sectionMap height graph → (∀ logq label, label ∈ Cartan.SharpContinuation.labels → |height logq label| < 1 / 2 ^ 22) → ∀ bound : ℝ, (∀ point ∈ graph.carrier, graph.slope point ≤ bound) → Cartan.FoldedSharpStripEstimates.GraphSlopeLE param sectionMap height bound

end Cartan.Spec
