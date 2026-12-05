import Cartan.Defs
import Cartan.Lib.FoldedCenterPreparation
import Cartan.Lib.FoldedSharpContinuation

namespace Cartan.Spec

/-- On every bounded open positive radius rectangle the closed jet bounds both partial derivatives of the height in radius and label. One constant works all the way down to radius zero and up to both label edges. -/
def folded_closed_jet_radius_box_partials : Prop :=
  ∀ (moving : Cartan.MovingData) (param : ℝ), 0 < param → Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → Cartan.FoldedCenterPreparation.SectionBuffer (Cartan.Folded.roundSection moving rows) → ∀ height : Cartan.Field ℝ, Cartan.SharpContinuation.ClosedJet param (Cartan.Folded.roundSection moving rows) height → ∀ upper : ℝ, 0 < upper → ∃ bound : ℝ, 0 ≤ bound ∧ ∀ radius ∈ Set.Ioo (0 : ℝ) upper, ∀ label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6), |Cartan.derivAxis 0 height (Real.log radius) label / radius| ≤ bound ∧ |Cartan.derivAxis 1 height (Real.log radius) label| ≤ bound

end Cartan.Spec
