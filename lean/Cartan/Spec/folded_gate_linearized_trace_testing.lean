import Cartan.Defs
import Cartan.Lib.FoldedGateJacobiTesting

namespace Cartan.Spec

/-- If a chamber speed annihilates the linearized physical residual at a gate solution on a fixed unit axis, testing gives equality in magnitude of the mixed area variation and the time-weighted mixed swept-volume variation. -/
def folded_gate_linearized_trace_testing : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → Cartan.Folded.CylinderBounds moving param → Cartan.SharpContinuation.FineCenters moving dim (fun rows force => let sectionMap := Cartan.Folded.roundSection moving rows; ∀ (time : unitInterval) map height, Cartan.SharpContinuation.Solution dim sectionMap force time map height → Cartan.SharpContinuation.ClosedJet param sectionMap height → ∀ speed : Cartan.Field ℝ, Cartan.SharpContinuation.ChamberSmooth speed → ∀ axis : Cartan.Vec dim, ‖axis‖ = 1 → (∀ beta label, Cartan.interior beta label → HasDerivAt (fun amp : ℝ => Cartan.FoldedGateJacobiTesting.traceResidual dim sectionMap force time axis beta label (height + amp • speed)) 0 0) → ∀ test, |Cartan.FoldedGateJacobiTesting.areaPairing param sectionMap height speed test| = |(1 - (time : ℝ)) * Cartan.FoldedGateJacobiTesting.volumePairing dim sectionMap force axis height speed test|)

end Cartan.Spec
