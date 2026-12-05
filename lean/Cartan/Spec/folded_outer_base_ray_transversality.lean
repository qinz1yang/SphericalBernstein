import Cartan.Defs
import Cartan.Lib.FoldedOuterMeridian

namespace Cartan.Spec

/-- On every outer strip the unit physical normal of the presented base has angular-ray pairing bounded away from zero, in absolute value, uniformly over all closed labels and axial directions. -/
def folded_outer_base_ray_transversality : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ (base : Set (Cartan.Sphere (dim + 5))) (height : Cartan.Field ℝ) (normal : Cartan.Vec (dim + 6) → Cartan.Vec (dim + 6)), Cartan.FoldedShortAngularCover.Presentation dim sectionMap base height → Cartan.FoldedGateNormalChart.SignedHypersurface dim base normal → ∀ cut > (0 : ℝ), Cartan.FoldedOuterMeridian.Transverse dim sectionMap normal height cut

end Cartan.Spec
