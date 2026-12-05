import Cartan.Defs
import Cartan.Lib.FoldedDoubledRayCone

namespace Cartan.Spec

/-- At every signed time, a supplied forward ray on a presented unit direction is the rotated parallel at the compact squared axial coordinate. Its values on the unit source sphere have norm one throughout the open amplitude band. -/
def folded_doubled_compact_ray_samples : Prop :=
  ∀ (moving : Cartan.MovingData) (param : ℝ), 0 < param → Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ ray : Cartan.FoldedDoubledRayAtlas.RayMap, Cartan.FoldedDoubledRayAtlas.Forward param sectionMap ray → Cartan.FoldedDoubledRayCone.SquareSamples param sectionMap ray

end Cartan.Spec
