import Cartan.Defs
import Cartan.Lib.FoldedParallelLevelJet

namespace Cartan.Spec

/-- At a regular rotated sample the angular distance gradient is the unit offset velocity. Its time component is the negative signed normal speed of the foot. -/
def folded_level_signed_distance_gradient : Prop :=
  ∀ (param : ℝ), 0 < param → ∀ (sectionMap : Cartan.Field (Cartan.Vec 4)), Cartan.FoldedParallelLevelJet.SignedFrames param (Cartan.Folded.sectionSlice sectionMap) → ∀ (height : Cartan.Field ℝ) (graph : Cartan.AngularCylinder.LevelGraph 6), Cartan.FoldedSharpLevelCoordinates.Presentation param sectionMap height graph → Cartan.FoldedParallelLevelJet.RayGradient param sectionMap graph.distance

end Cartan.Spec
