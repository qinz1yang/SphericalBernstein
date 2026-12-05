import Cartan.Defs
import Cartan.Lib.FoldedShortAngularCover

namespace Cartan.Spec

/-- For any closed-gate angular presentation of a short physical graph, the lifted meridian normal pairs positively with the round ray at its physical foot. Base meridian alignment fixes this sign. -/
def folded_short_graph_meridian_ray_orientation : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ (base : Set (Cartan.Sphere (dim + 5))) (height : Cartan.Field ℝ) (normal : Cartan.Vec (dim + 6) → Cartan.Vec (dim + 6)), Cartan.FoldedShortAngularCover.Presentation dim sectionMap base height → Cartan.FoldedGateNormalChart.SignedHypersurface dim base normal → Cartan.FoldedGateNormalChart.MeridianAlignment dim sectionMap height normal → ∃ radius > (0 : ℝ), ∀ (offset : Cartan.Vec (dim + 6) → ℝ) (angle : Cartan.Field ℝ), ContDiff ℝ Cartan.Round.smoothOrder offset → Cartan.FoldedGateNormalChart.SmallJet dim base 2 radius offset → Cartan.FoldedShortAngularCover.Presentation dim sectionMap (Cartan.Round.graph base normal offset) angle → Cartan.FoldedShortAngularCover.PositiveRays dim sectionMap angle base normal offset

end Cartan.Spec
