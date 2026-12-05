import Cartan.Defs
import Cartan.Lib.FoldedOuterMeridian

namespace Cartan.Spec

/-- On an outer strip a sufficiently small value error and first-derivative error in exp(logq) and label coordinates preserve the two closed gate bounds of an improved height. -/
def folded_outer_scaled_jet_gate_transfer : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ height : Cartan.Field ℝ, Cartan.SharpContinuation.ImprovedJet param sectionMap height → ∀ cut > (0 : ℝ), ∃ tolerance > (0 : ℝ), ∀ angle : Cartan.Field ℝ, Cartan.FoldedOuterMeridian.ValueClose dim cut tolerance angle height → Cartan.FoldedOuterMeridian.ScaledFirstClose dim cut tolerance angle height → (∀ logq label, logq ∈ Cartan.FoldedOuterMeridian.logZone dim cut → label ∈ Cartan.SharpContinuation.labels → |angle logq label| ≤ 1 / 2 ^ 23) ∧ (∀ logq label, logq ∈ Cartan.FoldedOuterMeridian.logZone dim cut → label ∈ (Set.Ioo (0 : ℝ) (Real.pi / 6)) → Real.sqrt (Cartan.SharpContinuation.slopeSq param sectionMap angle logq label) ≤ 1 / 120000)

end Cartan.Spec
