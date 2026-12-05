import Cartan.Defs
import Cartan.Lib.FoldedEndpointOrbits
import Cartan.Lib.PhysicalSchauderVariation

namespace Cartan.Spec

/-- A short signed graph has a unit regular meridian on the positive open chamber. The two velocities are independent and the axial radius and all three gap factors stay positive. -/
def physical_short_displaced_meridian_regular : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)), (k = 4 ∨ k = 6) → Cartan.PhysicalSignedTube.SignedTube k center normal → Cartan.PhysicalChamberForms.ChamberBounds k center → ∀ height : Cartan.PhysicalDistanceHomotopy.Height k, Cartan.PhysicalDistanceHomotopy.SignedC2 k center height → Cartan.PhysicalSchauderVariation.inTube k center height → Cartan.FoldedEndpointOrbits.RegularMeridian (Cartan.PhysicalDistanceHomotopy.displacedSection k center height)

end Cartan.Spec
