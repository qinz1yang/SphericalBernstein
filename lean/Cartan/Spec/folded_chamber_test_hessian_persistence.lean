import Cartan.Defs
import Cartan.Lib.FoldedSharpContinuation

namespace Cartan.Spec

/-- The shifted negative two-plane and the scale-one Hessian change bound give a chamber test with strictly negative Hessian at the specified height. -/
def folded_chamber_test_hessian_persistence : Prop :=
  ∀ (param : ℝ) (sectionMap : Cartan.Field (Cartan.Vec 4)) (height : Cartan.Field ℝ), Cartan.SharpContinuation.HessianBounds param sectionMap → Cartan.SharpContinuation.ChamberSmooth height → Cartan.SharpContinuation.ClosedJet param sectionMap height → ∃ test : Cartan.Folded.chamberTests, Cartan.SharpContinuation.areaHessian param sectionMap height test < 0

end Cartan.Spec
