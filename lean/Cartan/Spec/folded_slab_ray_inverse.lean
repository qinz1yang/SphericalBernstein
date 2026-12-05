import Cartan.Defs
import Cartan.Lib.FoldedSlabRayCoordinates

namespace Cartan.Spec

/-- A smooth map with the prescribed ray values has open image and a smooth inverse there. The buffered meridian and gap bounds give injectivity and full rank through both focal walls. -/
def folded_slab_ray_inverse : Prop :=
  ∀ (moving : Cartan.MovingData) (param : ℝ), 0 < param → Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ forward : Cartan.FoldedSlabRayCoordinates.Source → Cartan.AngularCylinder.Point 6, Cartan.FoldedSlabRayCoordinates.RayValues param sectionMap forward → ContDiffOn ℝ Cartan.Round.smoothOrder forward Cartan.FoldedSlabRayCoordinates.domain → IsOpen (forward '' Cartan.FoldedSlabRayCoordinates.domain) ∧ ∃ read : Cartan.AngularCylinder.Point 6 → Cartan.FoldedSlabRayCoordinates.Source, Set.LeftInvOn read forward Cartan.FoldedSlabRayCoordinates.domain ∧ ContDiffOn ℝ Cartan.Round.smoothOrder read (forward '' Cartan.FoldedSlabRayCoordinates.domain)

end Cartan.Spec
