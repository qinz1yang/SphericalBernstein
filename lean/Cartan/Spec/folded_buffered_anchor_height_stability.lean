import Cartan.Defs
import Cartan.Lib.FoldedShortAngularCover

namespace Cartan.Spec

/-- At log radius zero and label pi/12, every closed-gate presentation of an arbitrarily short physical graph has angular height arbitrarily close to the base height. A value bound on the physical offset suffices. -/
def folded_buffered_anchor_height_stability : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ (base : Set (Cartan.Sphere (dim + 5))) (height : Cartan.Field ℝ) (normal : Cartan.Vec (dim + 6) → Cartan.Vec (dim + 6)), Cartan.FoldedShortAngularCover.Presentation dim sectionMap base height → Cartan.FoldedGateNormalChart.SignedHypersurface dim base normal → ∀ tolerance : ℝ, 0 < tolerance → ∃ radius > (0 : ℝ), ∀ (offset : Cartan.Vec (dim + 6) → ℝ) (angle : Cartan.Field ℝ), (∀ foot ∈ Cartan.Round.inSpace base, |offset foot| < radius) → Cartan.FoldedShortAngularCover.Presentation dim sectionMap (Cartan.Round.graph base normal offset) angle → |angle 0 (Real.pi / 12) - height 0 (Real.pi / 12)| < tolerance

end Cartan.Spec
