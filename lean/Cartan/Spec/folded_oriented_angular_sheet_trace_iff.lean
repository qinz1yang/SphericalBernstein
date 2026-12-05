import Cartan.Defs
import Cartan.Lib.FoldedShortAngularCover

namespace Cartan.Spec

/-- For a signed graph already presented in both coordinates, with the positive normal ray pairing, the prescribed trace on all positive meridians is equivalent to the round graph equation in every base patch. -/
def folded_oriented_angular_sheet_trace_iff : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ (base : Set (Cartan.Sphere (dim + 5))) (normal : Cartan.Vec (dim + 6) → Cartan.Vec (dim + 6)), Cartan.FoldedGateNormalChart.SignedHypersurface dim base normal → ∀ width : ℝ, Cartan.Round.TubeCoordinates base normal width → ∀ (offset : Cartan.Vec (dim + 6) → ℝ) (angle : Cartan.Field ℝ), ContDiff ℝ Cartan.Round.smoothOrder offset → (∀ foot ∈ Cartan.Round.inSpace base, |offset foot| < width) → Cartan.FoldedGateNormalChart.SignedOn dim base offset → Cartan.FoldedShortAngularCover.Presentation dim sectionMap (Cartan.Round.graph base normal offset) angle → Cartan.FoldedShortAngularCover.PositiveRays dim sectionMap angle base normal offset → ∀ force : Cartan.Vec (dim + 6) → ℝ, Cartan.FoldedCenterPreparation.SignedForce dim force → ∀ next : unitInterval, let graph := Cartan.Folded.physicalAngularGraph param sectionMap angle; (∀ beta label, Cartan.interior beta label → ∀ axis : Cartan.Vec dim, ‖axis‖ = 1 → (Cartan.physicalGeometry dim graph beta label).trace = (1 - (next : ℝ)) * force (Cartan.Folded.meridianPoint axis (graph beta label))) ↔ Cartan.FoldedGateNormalChart.SignedEquation dim base normal force next offset

end Cartan.Spec
