import Cartan.Defs
import Cartan.Lib.FoldedGateSpeedTransfer

namespace Cartan.Spec

/-- On the half-cylinder with nonpositive log radius ratio, a smooth angular representative of a smooth signed physical speed has bounded value and center dual-gradient norm, uniformly up to the axial face and chamber walls. -/
def folded_gate_angular_speed_axial_bound : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ force : Cartan.Vec (dim + 6) → ℝ, ∀ (time : unitInterval) (map : Cartan.SharpContinuation.SphereMap dim) (height : Cartan.Field ℝ), Cartan.SharpContinuation.Solution dim sectionMap force time map height → Cartan.SharpContinuation.ClosedJet param sectionMap height → ∀ normal : Cartan.Vec (dim + 6) → Cartan.Vec (dim + 6), Cartan.FoldedGateNormalChart.SignedHypersurface dim (Set.range map) normal → ∀ speed : Cartan.Vec (dim + 6) → ℝ, Cartan.Round.SmoothAlong (dim + 4) (Cartan.Round.inSpace (Set.range map)) speed → Cartan.FoldedGateNormalChart.SignedOn dim (Set.range map) speed → ∀ angular : Cartan.Field ℝ, Cartan.SharpContinuation.ChamberSmooth angular → Cartan.FoldedGateSpeedTransfer.Represents dim sectionMap height normal speed angular → ∃ bound : ℝ, Cartan.FoldedGateSpeedTransfer.JetBoundOn param sectionMap angular (Set.Iic (0 : ℝ)) bound

end Cartan.Spec
