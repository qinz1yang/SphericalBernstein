import Cartan.Defs
import Cartan.Lib.FoldedMeridianRayIncidence

namespace Cartan.Spec

/-- At the fixed interior site, base alignment gives positive ray pairing when the physical first jet is small and the angular value at that site is close to its base value. -/
def folded_meridian_ray_local_anchor_sign : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ (base : Set (Cartan.Sphere (dim + 5))) (height : Cartan.Field ℝ) (normal : Cartan.Vec (dim + 6) → Cartan.Vec (dim + 6)), Cartan.FoldedShortAngularCover.Presentation dim sectionMap base height → Cartan.FoldedGateNormalChart.SignedHypersurface dim base normal → Cartan.FoldedGateNormalChart.MeridianAlignment dim sectionMap height normal → ∃ tolerance > (0 : ℝ), ∃ radius > (0 : ℝ), ∀ (offset : Cartan.Vec (dim + 6) → ℝ) (angle : Cartan.Field ℝ), ContDiff ℝ Cartan.Round.smoothOrder offset → Cartan.FoldedGateNormalChart.SmallJet dim base 1 radius offset → Cartan.FoldedShortAngularCover.Presentation dim sectionMap (Cartan.Round.graph base normal offset) angle → |angle 0 (Real.pi / 12) - height 0 (Real.pi / 12)| < tolerance → let meridian := Cartan.Folded.physicalAngularGraph param sectionMap angle; ∃ site ∈ Cartan.FoldedMeridianRayIncidence.incidence meridian base normal offset, site.1 = (Cartan.Folded.sectionBeta sectionMap 0 (Real.pi / 12), Real.pi / 12) ∧ 0 < Cartan.FoldedMeridianRayIncidence.pairing meridian normal offset site

end Cartan.Spec
