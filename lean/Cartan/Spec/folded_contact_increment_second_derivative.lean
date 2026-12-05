import Cartan.Defs
import Cartan.Lib.FoldedChamberAreaPath

namespace Cartan.Spec

/-- Joint regularity on the compact test support allows two differentiations of the contact increment and gives the frozen chamber area Hessian. -/
def folded_contact_increment_second_derivative : Prop :=
  ∀ (param : ℝ) (sectionMap : Cartan.Field (Cartan.Vec 4)) (height : Cartan.Field ℝ) (test : Cartan.Folded.chamberTests), (∀ site ∈ tsupport test.val, ContDiffAt ℝ 2 (Function.uncurry (Cartan.FoldedChamberAreaPath.lineDensity param sectionMap height test)) ((0 : ℝ), site)) → HasDerivAt (deriv (Cartan.FoldedChamberAreaPath.contactIncrement param sectionMap height test)) (Cartan.SharpContinuation.areaHessian param sectionMap height test) 0

end Cartan.Spec
