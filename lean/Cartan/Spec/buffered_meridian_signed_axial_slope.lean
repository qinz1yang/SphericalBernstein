import Cartan.Defs
import Cartan.Lib.FoldedLiftChamberChords

namespace Cartan.Spec

/-- Strict descent of the squared axial entry as a function of squared source radius gives a negative derivative of the signed axial entry in beta, even at beta equal to pi over two. -/
def buffered_meridian_signed_axial_slope : Prop :=
  ∀ sectionMap : Cartan.Field (Cartan.Vec 4), Cartan.FoldedSquareTube.RadialDescent sectionMap → ∀ site ∈ Cartan.FoldedLiftChords.chamber, ContDiffAt ℝ 1 (Function.uncurry sectionMap) site → deriv (fun beta => sectionMap beta site.2 2) site.1 < 0

end Cartan.Spec
