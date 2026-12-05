import Cartan.Defs
import Cartan.Lib.FoldedOuterRootCalculus

namespace Cartan.Spec

/-- In signed radial, label and height coordinates there is a smooth unit meridian on an open neighborhood of the closed labels inside the height buffer. At finite logarithmic times it equals the physical sample on a fixed unit axis, and orbit intersection with an invariant set is equivalent to membership of this representative. -/
def folded_outer_signed_meridian_chart : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∃ (axis : Cartan.Vec dim) (ray : Cartan.FoldedOuterRootCalculus.Point → Cartan.Vec (dim + 6)) (source : Set Cartan.FoldedOuterRootCalculus.Point), Cartan.FoldedOuterRootCalculus.RayCoordinates dim sectionMap axis ray source

end Cartan.Spec
