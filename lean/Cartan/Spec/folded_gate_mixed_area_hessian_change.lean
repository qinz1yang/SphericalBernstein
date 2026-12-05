import Cartan.Defs
import Cartan.Lib.FoldedGateJacobiTesting

namespace Cartan.Spec

/-- At a closed height, the difference of the mixed area Hessian and its center value on an approximable speed and a unit test is bounded by the full scale-one Hessian-change budget times the speed norm. -/
def folded_gate_mixed_area_hessian_change : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → Cartan.Folded.CylinderBounds moving param → Cartan.SharpContinuation.FineCenters moving dim (fun rows _ => let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.SharpContinuation.HessianBounds param sectionMap → ∀ height speed : Cartan.Field ℝ, Cartan.SharpContinuation.ChamberSmooth height → Cartan.SharpContinuation.ClosedJet param sectionMap height → Cartan.SharpContinuation.ChamberSmooth speed → Cartan.SharpContinuation.ClosedJet param sectionMap speed → Cartan.FoldedEnergyTesting.InTestClosure param sectionMap speed → ∀ test, Cartan.FoldedEnergyTesting.UnitTest param sectionMap test → |Cartan.FoldedGateJacobiTesting.areaPairing param sectionMap height speed test - Cartan.FoldedEnergyTesting.centerPairing param sectionMap speed test| ≤ (791 / 2 ^ 23 + 351 / 120000) * Cartan.FoldedEnergyTesting.energyNorm param sectionMap speed)

end Cartan.Spec
