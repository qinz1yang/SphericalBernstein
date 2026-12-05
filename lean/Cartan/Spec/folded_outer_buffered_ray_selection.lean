import Cartan.Defs
import Cartan.Lib.FoldedOuterMeridian

namespace Cartan.Spec

/-- Under uniform base transversality a short rotation-invariant graph meets each buffered ray orbit at exactly one angular height. The readout is uniformly as close to the old height as prescribed. -/
def folded_outer_buffered_ray_selection : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ (base : Set (Cartan.Sphere (dim + 5))) (height : Cartan.Field ℝ) (normal : Cartan.Vec (dim + 6) → Cartan.Vec (dim + 6)), Cartan.FoldedShortAngularCover.Presentation dim sectionMap base height → Cartan.FoldedGateNormalChart.SignedHypersurface dim base normal → ∀ cut > (0 : ℝ), Cartan.FoldedOuterMeridian.Transverse dim sectionMap normal height cut → ∀ tolerance > (0 : ℝ), ∃ radius > (0 : ℝ), ∀ offset : Cartan.Vec (dim + 6) → ℝ, ContDiff ℝ Cartan.Round.smoothOrder offset → Cartan.FoldedGateNormalChart.SmallJet dim base 2 radius offset → let image := Cartan.Round.graph base normal offset; Cartan.invariant image → ∃ angle : Cartan.Field ℝ, Cartan.FoldedOuterMeridian.Reads dim sectionMap image cut angle ∧ Cartan.FoldedOuterMeridian.ValueClose dim cut tolerance angle height

end Cartan.Spec
