import Cartan.Defs
import Cartan.Lib.FoldedEnergyTesting

namespace Cartan.Spec

/-- The error from linearizing the first area variation from zero to a closed height is at most half the Hessian-change budget times the height norm on each unit interior test. -/
def folded_area_segment_test_remainder : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → Cartan.Folded.CylinderBounds moving param → Cartan.SharpContinuation.FineCenters moving dim (fun rows _ => let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.SharpContinuation.HessianBounds param sectionMap → ∀ height, Cartan.SharpContinuation.ChamberSmooth height → Cartan.SharpContinuation.ClosedJet param sectionMap height → Cartan.FoldedEnergyTesting.InTestClosure param sectionMap height → ∀ test, Cartan.FoldedEnergyTesting.UnitTest param sectionMap test → |Cartan.FoldedEnergyTesting.firstVariation param sectionMap height test - Cartan.FoldedEnergyTesting.firstVariation param sectionMap 0 test - Cartan.FoldedEnergyTesting.centerPairing param sectionMap height test| ≤ ((791 / 2 ^ 23 + 351 / 120000) / 2) * Cartan.FoldedEnergyTesting.energyNorm param sectionMap height)

end Cartan.Spec
