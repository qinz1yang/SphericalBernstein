import Cartan.Defs
import Cartan.Lib.FoldedGateNormalChart

namespace Cartan.Spec

/-- Every closed-gate embedding has a smooth unit normal agreeing with the positive meridian normal. Its connected image and this normal have the signed symmetries, and the zero physical normal offset satisfies the prescribed equation in every patch. -/
def folded_gate_meridian_coorientation : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ force : Cartan.Vec (dim + 6) → ℝ, Cartan.FoldedCenterPreparation.SignedForce dim force → ∀ (time : unitInterval) (map : Cartan.SharpContinuation.SphereMap dim) (height : Cartan.Field ℝ), Cartan.SharpContinuation.Solution dim sectionMap force time map height → Cartan.SharpContinuation.ClosedJet param sectionMap height → ∃ normal : Cartan.Vec (dim + 6) → Cartan.Vec (dim + 6), Cartan.FoldedGateNormalChart.SignedHypersurface dim (Set.range map) normal ∧ Cartan.FoldedGateNormalChart.MeridianAlignment dim sectionMap height normal ∧ Cartan.FoldedGateNormalChart.SignedEquation dim (Set.range map) normal force time 0

end Cartan.Spec
