import Cartan.Defs
import Cartan.Lib.FoldedOuterRootCalculus

namespace Cartan.Spec

/-- The closure of the old finite roots in exp(logq), label and height coordinates is compact and lies in the open meridian chart. At each point of the closure the ray lies on the base and its vertical derivative has nonzero pairing with the base normal. -/
def folded_outer_compact_transverse_trace : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ (base : Set (Cartan.Sphere (dim + 5))) (height : Cartan.Field ℝ) (normal : Cartan.Vec (dim + 6) → Cartan.Vec (dim + 6)), Cartan.FoldedShortAngularCover.Presentation dim sectionMap base height → Cartan.FoldedGateNormalChart.SignedHypersurface dim base normal → ∀ cut > (0 : ℝ), Cartan.FoldedOuterMeridian.Transverse dim sectionMap normal height cut → ∀ (axis : Cartan.Vec dim) (ray : Cartan.FoldedOuterRootCalculus.Point → Cartan.Vec (dim + 6)) (source : Set Cartan.FoldedOuterRootCalculus.Point), Cartan.FoldedOuterRootCalculus.RayCoordinates dim sectionMap axis ray source → let trace := Cartan.FoldedOuterRootCalculus.rootTrace (Cartan.FoldedOuterMeridian.logZone dim cut) height; IsCompact trace ∧ trace ⊆ source ∧ ∀ point ∈ trace, ray point ∈ Cartan.Round.inSpace base ∧ inner ℝ (normal (ray point)) (Cartan.FoldedOuterRootCalculus.vertical ray point) ≠ 0

end Cartan.Spec
