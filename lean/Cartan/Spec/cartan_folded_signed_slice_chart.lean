import Cartan.Defs
import Cartan.Lib.FoldedMeridianControl

namespace Cartan.Spec

/-- At each fixed target radius, the radial inverse gives a twice continuously differentiable unit meridian through the seam and both walls. Changing the sign of the source label negates its second and third coordinates. -/
def cartan_folded_signed_slice_chart : Prop :=
  ∀ (moving : Cartan.MovingData) (param : ℝ), Cartan.closedChart moving → Cartan.geoParams param → ∀ logq : ℝ, Cartan.FoldedMeridian.SignedSection (Cartan.angularSlice moving param logq)

end Cartan.Spec
