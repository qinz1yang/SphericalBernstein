import Cartan.Defs
import Cartan.Lib.FoldedGateJacobiTesting

namespace Cartan.Spec

/-- The mixed volume variation at a closed height is bounded by 1/65536 times the center energy norm of the speed on each unit test, for every unit axis. -/
def folded_gate_mixed_volume_bound : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → Cartan.Folded.CylinderBounds moving param → Cartan.SharpContinuation.FineCenters moving dim (fun rows force => let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.SharpContinuation.SmallVolumeDerivative dim sectionMap force → ∀ (axis : Cartan.Vec dim), ‖axis‖ = 1 → ∀ height speed : Cartan.Field ℝ, Cartan.SharpContinuation.ChamberSmooth height → Cartan.SharpContinuation.ClosedJet param sectionMap height → Cartan.SharpContinuation.ChamberSmooth speed → Cartan.SharpContinuation.ClosedJet param sectionMap speed → ∀ test, Cartan.FoldedEnergyTesting.UnitTest param sectionMap test → |Cartan.FoldedGateJacobiTesting.volumePairing dim sectionMap force axis height speed test| ≤ (1 / 65536) * Cartan.FoldedEnergyTesting.energyNorm param sectionMap speed)

end Cartan.Spec
