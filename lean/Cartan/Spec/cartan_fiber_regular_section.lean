import Cartan.Defs
import Cartan.Lib.PhysicalFiberCoordinateData

namespace Cartan.Spec

/-- On the positive regular chamber the physical section is twice continuously differentiable and its cofactor normal is continuously differentiable. Both have unit norm, and the meridian Gram determinant, the three gaps and the axial coordinate are nonzero. -/
def cartan_fiber_regular_section : Prop :=
  ∀ (dim : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (dim + 6) → Cartan.Vec (dim + 6)), (dim = 4 ∨ dim = 6) → Cartan.PhysicalSignedTube.SignedTube dim center normal → Cartan.PhysicalChamberForms.ChamberBounds dim center → ∀ beta label, Cartan.interior beta label → Cartan.PhysicalFiberCoordinateData.RegularSection dim center beta label

end Cartan.Spec
