import Cartan.Defs
import Cartan.Lib.FoldedGateAxialSpeedSamples

namespace Cartan.Spec

/-- On the open positive chamber the angular velocity pairs with the canonical four-dimensional meridian normal with absolute value uniformly bounded away from zero, for every height in the closed jet gate. -/
def folded_axial_meridian_conormal_floor : Prop :=
  ∀ (moving : Cartan.MovingData) (param : ℝ), 0 < param → Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ height : Cartan.Field ℝ, Cartan.SharpContinuation.ChamberSmooth height → Cartan.SharpContinuation.ClosedJet param sectionMap height → ∃ lower : ℝ, 0 < lower ∧ ∀ radius ∈ Set.Ioc (0 : ℝ) 1, ∀ label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6), lower ≤ |Cartan.FoldedGateAxialSpeedSamples.meridianPairing param sectionMap height (radius, label)|

end Cartan.Spec
