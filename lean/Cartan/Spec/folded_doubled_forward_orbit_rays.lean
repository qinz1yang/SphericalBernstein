import Cartan.Defs
import Cartan.Lib.FoldedDoubledRayAtlas

namespace Cartan.Spec

/-- Lift the prepared normal great circles to a smooth, even family on signed time and nonzero source matrix directions. On the unit source sphere at nonzero time this family has exactly the prescribed rotated chamber values in the open height band. -/
def folded_doubled_forward_orbit_rays : Prop :=
  ∀ (moving : Cartan.MovingData) (param : ℝ), 0 < param → Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∃ ray : Cartan.FoldedDoubledRayAtlas.RayMap, Cartan.FoldedDoubledRayAtlas.Forward param sectionMap ray

end Cartan.Spec
