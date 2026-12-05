import Cartan.Defs
import Cartan.Lib.FoldedGateAxialSpeedSamples

namespace Cartan.Spec

/-- Every lower bound for the principal meridian pairing in absolute value transfers to the given physical unit normal on the full signed strip, including both walls and the seam. -/
def folded_axial_normal_pairing_closure : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ (force : Cartan.Vec (dim + 6) → ℝ) (time : unitInterval) (map : Cartan.SharpContinuation.SphereMap dim) (height : Cartan.Field ℝ), Cartan.SharpContinuation.Solution dim sectionMap force time map height → Cartan.SharpContinuation.ClosedJet param sectionMap height → ∀ axis : Cartan.Vec dim, ‖axis‖ = 1 → let samples := Cartan.FoldedGateAxialSpeedSamples.rayJet sectionMap height axis; let box := Cartan.FoldedGateAxialSpeedSamples.radiusBox; let carrier := Cartan.Round.inSpace (Set.range map); Set.MapsTo (fun site => (samples site).1) box carrier → ContinuousOn samples box → ∀ normal : Cartan.Vec (dim + 6) → Cartan.Vec (dim + 6), Cartan.FoldedGateNormalChart.SignedHypersurface dim (Set.range map) normal → ContinuousOn normal carrier → ∀ lower : ℝ, (∀ radius ∈ Set.Ioc (0 : ℝ) 1, ∀ label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6), lower ≤ |Cartan.FoldedGateAxialSpeedSamples.meridianPairing param sectionMap height (radius, label)|) → ∀ site ∈ box, lower ≤ |inner ℝ (samples site).2 (normal (samples site).1)|

end Cartan.Spec
