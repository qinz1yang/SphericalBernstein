import Cartan.Defs
import Cartan.Lib.FoldedEnergyTesting

namespace Cartan.Spec

/-- Testing the physical prescribed-trace equation on the regular chamber and subtracting the frozen center prescription costs at most 1/65536 times the height norm per unit test. -/
def folded_prescription_weak_test_residual : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → Cartan.Folded.CylinderBounds moving param → Cartan.SharpContinuation.FineCenters moving dim (fun rows force => let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.SharpContinuation.SmallVolumeDerivative dim sectionMap force → ∀ time ∈ Set.Icc (0 : ℝ) 1, ∀ map height, Cartan.SharpContinuation.Solution dim sectionMap force time map height → Cartan.SharpContinuation.ClosedJet param sectionMap height → ∀ test, Cartan.FoldedEnergyTesting.UnitTest param sectionMap test → |Cartan.FoldedEnergyTesting.firstVariation param sectionMap height test - (1 - time) * Cartan.FoldedEnergyTesting.firstVariation param sectionMap 0 test| ≤ (1 / 65536) * Cartan.FoldedEnergyTesting.energyNorm param sectionMap height)

end Cartan.Spec
