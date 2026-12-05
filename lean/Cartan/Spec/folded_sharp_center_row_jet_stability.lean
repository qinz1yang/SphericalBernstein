import Cartan.Defs
import Cartan.Lib.FoldedSharpCenterForceCoordinates

namespace Cartan.Spec

/-- Smooth cap agreement and sufficiently close six-jets control the increase of the physical profile magnitude and of its offset gradient length uniformly on regular rays at all log radii. -/
def folded_sharp_center_row_jet_stability : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → let original := Cartan.Folded.fittedRows moving param; let fitted := Cartan.Folded.roundSection moving original; let model := Cartan.FoldedSlabTraceCoordinates.weightedCenter dim param fitted; ∀ tolerance : ℝ, 0 < tolerance → ∃ cutoff : ℝ, 0 < cutoff ∧ ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows original rows → Cartan.FoldedCenterPreparation.SixJetClose original rows cutoff → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → let profile := Cartan.FoldedSlabTraceCoordinates.weightedCenter dim param sectionMap; ∀ logq label : ℝ, label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6) → ∀ offset : ℝ, |offset| < 1 / 2 ^ 22 → |profile logq label| ≤ |model logq label| + tolerance ∧ Cartan.FoldedSharpCenterForceCoordinates.chartSlope param sectionMap profile logq label offset ≤ Cartan.FoldedSharpCenterForceCoordinates.chartSlope param fitted model logq label offset + tolerance

end Cartan.Spec
