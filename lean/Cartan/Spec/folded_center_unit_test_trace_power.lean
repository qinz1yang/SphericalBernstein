import Cartan.Defs
import Cartan.Lib.FoldedCenterTraceMass

namespace Cartan.Spec

/-- On a sufficiently fine prepared center, the squared first variation on each unit test is bounded by the chamber integral of the squared physical trace times the squared normal speed of unit angular height, against center mass. -/
def folded_center_unit_test_trace_power : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → Cartan.SharpContinuation.FineCenters moving dim (fun rows _ => let sectionMap := Cartan.Folded.roundSection moving rows; ∀ test : Cartan.Folded.chamberTests, Cartan.FoldedEnergyTesting.UnitTest param sectionMap test → ENNReal.ofReal (Cartan.FoldedEnergyTesting.firstVariation param sectionMap 0 test ^ 2) ≤ Cartan.FoldedCenterTraceMass.chamberPower dim sectionMap)

end Cartan.Spec
