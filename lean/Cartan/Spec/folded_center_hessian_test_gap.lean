import Cartan.Defs
import Cartan.Lib.FoldedEnergyTesting

namespace Cartan.Spec

/-- Given the stipulated center Hessian bounds, any upper bound for the mixed center variation over the unit test ball dominates 255/65536 times the energy norm of an approximable gated direction. -/
def folded_center_hessian_test_gap : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → Cartan.Folded.CylinderBounds moving param → Cartan.SharpContinuation.FineCenters moving dim (fun rows _ => let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.SharpContinuation.HessianBounds param sectionMap → ∀ height, Cartan.SharpContinuation.ChamberSmooth height → Cartan.SharpContinuation.ClosedJet param sectionMap height → Cartan.FoldedEnergyTesting.InTestClosure param sectionMap height → ∀ bound : ℝ, 0 ≤ bound → (∀ test, Cartan.FoldedEnergyTesting.UnitTest param sectionMap test → |Cartan.FoldedEnergyTesting.centerPairing param sectionMap height test| ≤ bound) → (255 / 65536) * Cartan.FoldedEnergyTesting.energyNorm param sectionMap height ≤ bound)

end Cartan.Spec
