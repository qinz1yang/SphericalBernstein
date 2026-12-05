import Cartan.Defs
import Cartan.Lib.FoldedGateNormalChart

namespace Cartan.Spec

/-- Over a gate solution with improved height and slope, a sufficiently small smooth physical normal graph belongs to the image gate at a given time exactly when its offset is signed on the base and solves the oriented physical trace equation. -/
def folded_gate_short_normal_equation_iff : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ force : Cartan.Vec (dim + 6) → ℝ, Cartan.FoldedCenterPreparation.SignedForce dim force → ∀ (time : unitInterval) (map : Cartan.SharpContinuation.SphereMap dim) (height : Cartan.Field ℝ), Cartan.SharpContinuation.Solution dim sectionMap force time map height → Cartan.SharpContinuation.ClosedJet param sectionMap height → Cartan.SharpContinuation.ImprovedJet param sectionMap height → ∀ normal, Cartan.FoldedGateNormalChart.SignedHypersurface dim (Set.range map) normal → Cartan.FoldedGateNormalChart.MeridianAlignment dim sectionMap height normal → ∃ radius : ℝ, 0 < radius ∧ ∀ (next : unitInterval) (candidate : Cartan.FoldedGateImages.Surface dim) (offset : Cartan.Vec (dim + 6) → ℝ), ContDiff ℝ Cartan.Round.smoothOrder offset → Cartan.FoldedGateNormalChart.SmallJet dim (Set.range map) 2 radius offset → (candidate : Set _) = Cartan.Round.graph (Set.range map) normal offset → ((next, candidate) ∈ Cartan.FoldedGateImages.imageGate dim sectionMap force ↔ Cartan.FoldedGateNormalChart.SignedEquation dim (Set.range map) normal force next offset)

end Cartan.Spec
