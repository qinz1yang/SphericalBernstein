import Cartan.Defs
import Cartan.Lib.PhysicalDistanceChamberVariation

namespace Cartan.Spec

/-- The density has a continuous fiber derivative on the open tube over the open chamber. The derivative is bounded on bounded jets because the square root of the Gram determinant is the norm of the vector of two by two minors. -/
def cartan_physical_distance_fiber_density_estimates : Prop :=
  ∀ (dim : ℕ) (center : Cartan.PhysicalCenter), Cartan.PhysicalDistanceChamberVariation.RegularSection dim center → (∀ pair ∈ Cartan.PhysicalDistanceChamberVariation.tubeJets dim, 0 < Cartan.PhysicalDistanceChamberVariation.meridianDet dim center pair.1 pair.2) → Cartan.PhysicalDistanceChamberVariation.ControlledDensity dim center

end Cartan.Spec
