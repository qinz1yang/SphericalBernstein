import Cartan.Defs
import Cartan.Lib.FoldedEnergyTesting

namespace Cartan.Spec

/-- The first area variation of a sufficiently fine center has absolute value at most two to the minus fifty-two on the unit ball of compact signed chamber tests. -/
def folded_center_first_variation_test_bound : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.compactForceBounds moving param → Cartan.Folded.BufferedTube moving param → Cartan.Folded.CylinderBounds moving param → Cartan.SharpContinuation.FineCenters moving dim (fun rows _ => let sectionMap := Cartan.Folded.roundSection moving rows; ∀ test, Cartan.FoldedEnergyTesting.UnitTest param sectionMap test → |Cartan.FoldedEnergyTesting.firstVariation param sectionMap 0 test| ≤ 1 / 2 ^ 52)

end Cartan.Spec
