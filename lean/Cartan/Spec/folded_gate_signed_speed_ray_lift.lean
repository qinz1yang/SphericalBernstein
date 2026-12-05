import Cartan.Defs
import Cartan.Lib.FoldedGateSpeedTransfer

namespace Cartan.Spec

/-- Every smooth signed speed on the closed-gate surface has a chamber-smooth, continuous, odd angular representative. Multiplication by the oriented normal component of the height ray recovers the physical speed on every finite signed meridian and every unit axis. -/
def folded_gate_signed_speed_ray_lift : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ force : Cartan.Vec (dim + 6) → ℝ, ∀ (time : unitInterval) (map : Cartan.SharpContinuation.SphereMap dim) (height : Cartan.Field ℝ), Cartan.SharpContinuation.Solution dim sectionMap force time map height → Cartan.SharpContinuation.ClosedJet param sectionMap height → ∀ normal : Cartan.Vec (dim + 6) → Cartan.Vec (dim + 6), Cartan.FoldedGateNormalChart.SignedHypersurface dim (Set.range map) normal → ∀ speed : Cartan.Vec (dim + 6) → ℝ, Cartan.Round.SmoothAlong (dim + 4) (Cartan.Round.inSpace (Set.range map)) speed → Cartan.FoldedGateNormalChart.SignedOn dim (Set.range map) speed → ∃ angular : Cartan.Field ℝ, Cartan.SharpContinuation.ChamberSmooth angular ∧ ContinuousOn (Function.uncurry angular) (Set.prod (Set.univ : Set ℝ) Cartan.SharpContinuation.labels) ∧ (∀ logq label, label ∈ Cartan.SharpContinuation.labels → angular logq (-label) = -angular logq label) ∧ Cartan.FoldedGateSpeedTransfer.Represents dim sectionMap height normal speed angular

end Cartan.Spec
