import Cartan.Defs
import Cartan.Lib.FoldedShortAngularCover

namespace Cartan.Spec

/-- Two closed-gate angular sheets representing the same surface on overlapping radial regions determine a global angular presentation. At finite radii the ordered meridian and the buffered ray identify the two heights on the overlap. -/
def folded_normal_overlap_angular_presentation : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ (surface : Set (Cartan.Sphere (dim + 5))) (cut : ℝ), 0 < cut → ∀ innerHeight outerHeight : Cartan.Field ℝ, Cartan.FoldedShortAngularCover.SheetOn dim sectionMap surface (Set.Iio (2 * cut)) innerHeight → Cartan.FoldedShortAngularCover.SheetOn dim sectionMap surface (Set.Ioi cut) outerHeight → ∃ angle : Cartan.Field ℝ, Cartan.FoldedShortAngularCover.Presentation dim sectionMap surface angle

end Cartan.Spec
