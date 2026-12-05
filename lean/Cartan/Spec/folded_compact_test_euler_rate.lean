import Cartan.Defs
import Cartan.Lib.FoldedGateJacobiTesting
import Cartan.Lib.FoldedCenterPreparation

namespace Cartan.Spec

/-- Testing the directional derivative of the chamber Euler trace against a compact interior test gives the negative mixed area variation with the reference slice measure. A constant multiplier may be taken outside the test integral. -/
def folded_compact_test_euler_rate : Prop :=
  ∀ (moving : Cartan.MovingData) (param : ℝ), 0 < param → Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ height speed : Cartan.Field ℝ, Cartan.SharpContinuation.ChamberSmooth height → Cartan.SharpContinuation.ChamberSmooth speed → (∀ logq label : ℝ, label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6) → |height logq label| ≤ 1 / 2 ^ 23) → ∀ (scale : ℝ) (load : Cartan.Field ℝ), (∀ logq label : ℝ, label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6) → HasDerivAt (fun amp : ℝ => Cartan.contactTrace (Cartan.Folded.sectionSlice sectionMap) param (height + amp • speed) logq label) (scale * load logq label) 0) → ∀ test : Cartan.Folded.chamberTests, Cartan.FoldedGateJacobiTesting.areaPairing param sectionMap height speed test = -scale * (∫ logq : ℝ, ∫ label in (0 : ℝ)..(Real.pi / 6), Cartan.timeWeight param logq / Cartan.timeRate param logq * (3 * Real.cos (3 * label)) * (Cartan.measureSlice (Cartan.Folded.sectionSlice sectionMap) param logq label).jac * load logq label * Cartan.SharpContinuation.testField test logq label)

end Cartan.Spec
