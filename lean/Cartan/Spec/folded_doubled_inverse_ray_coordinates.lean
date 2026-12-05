import Cartan.Defs
import Cartan.Lib.FoldedDoubledRayAtlas

namespace Cartan.Spec

/-- Invert the buffered normal rays on the full unit angular sphere, including repeated eigenvalues and time zero. Radial projection gives an open ambient tube with smooth signed distance and foot, reflection symmetry and unit angular distance gradient. -/
def folded_doubled_inverse_ray_coordinates : Prop :=
  ∀ (moving : Cartan.MovingData) (param : ℝ), 0 < param → Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ ray : Cartan.FoldedDoubledRayAtlas.RayMap, Cartan.FoldedDoubledRayAtlas.Forward param sectionMap ray → Nonempty (Cartan.FoldedDoubledRayAtlas.Coordinates ray)

end Cartan.Spec
