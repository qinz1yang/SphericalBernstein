import Cartan.Defs
import Cartan.Lib.PhysicalTubeTransfer

namespace Cartan.Spec

/-- For either physical dimension, the graph bounds and sampled center frame imply that the differential of the center normal exponential into the ambient Euclidean space is injective on the full product tangent space at every (x,t) with |t| ≤ 1/1024, including both endpoints. The proof uses the potential estimate to bound each principal curvature in magnitude by 67. -/
def cartan_physical_offset_full_rank : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (parametrize : Cartan.PhysicalTubeTransfer.Parametrization k) (normal : Cartan.PhysicalTubeTransfer.AmbientField k), (k = 4 ∨ k = 6) → Cartan.physicalBounds k center → Cartan.PhysicalTubeTransfer.CenterFrame k center parametrize normal → Cartan.PhysicalTubeTransfer.FullRank parametrize normal

end Cartan.Spec
