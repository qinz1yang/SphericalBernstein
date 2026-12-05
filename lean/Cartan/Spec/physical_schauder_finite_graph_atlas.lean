import Cartan.Defs
import Cartan.Lib.PhysicalSchauderAtlas

namespace Cartan.Spec

/-- The compact physical center has a finite collection of embedded graph charts on balls of radius three. Ambient compactly supported cutoffs sum to one on the center and project strictly inside the concentric unit balls. -/
def physical_schauder_finite_graph_atlas : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)), Cartan.PhysicalSignedTube.SignedTube k center normal → Nonempty (Cartan.PhysicalSchauderAtlas.Atlas (k + 4) (k + 6) (Cartan.PhysicalDistanceSchauder.centerSet k center))

end Cartan.Spec
