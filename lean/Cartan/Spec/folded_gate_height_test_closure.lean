import Cartan.Defs
import Cartan.Lib.FoldedEnergyTesting

namespace Cartan.Spec

/-- Every closed-gate solution height has nonnegative squared energy and can be approximated in the center energy norm by compact smooth interior chamber tests. -/
def folded_gate_height_test_closure : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → Cartan.Folded.CylinderBounds moving param → Cartan.SharpContinuation.FineCenters moving dim (fun rows force => let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.SharpContinuation.OnClosedGate dim sectionMap force (fun height => 0 ≤ Cartan.SharpContinuation.energySq param sectionMap height ∧ Cartan.FoldedEnergyTesting.InTestClosure param sectionMap height))

end Cartan.Spec
