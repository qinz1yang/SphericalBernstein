import Cartan.Defs
import Cartan.Lib.PhysicalDistanceChamberVariation

namespace Cartan.Spec

/-- For every interior label and every first jet with height in the open tube, the two meridian graph velocities are independent. Use the section lift to the source sphere and the injective differential of the normal ray map. -/
def cartan_physical_distance_meridian_jet_rank : Prop :=
  ∀ (dim : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (dim + 6) → Cartan.Vec (dim + 6)), (dim = 4 ∨ dim = 6) → Cartan.PhysicalSignedTube.SignedTube dim center normal → ∀ pair ∈ Cartan.PhysicalDistanceChamberVariation.tubeJets dim, 0 < Cartan.PhysicalDistanceChamberVariation.meridianDet dim center pair.1 pair.2

end Cartan.Spec
