import Cartan.Defs
import Cartan.Lib.PhysicalOffsetRankData

namespace Cartan.Spec

/-- Assume `NormalEmbedding` of class C^4 for the position and C^3 for the pulled-back normal. The ambient position differential is injective, and at every real time the ray map differential combines the cosine- and sine-weighted spatial derivatives with the time velocity times a unit direction perpendicular to both spatial differential images. -/
def cartan_round_offset_ray_differential : Prop :=
  ∀ (dim : ℕ) (parametrize : Cartan.PhysicalTubeTransfer.Parametrization dim) (normal : Cartan.PhysicalTubeTransfer.AmbientField dim), Cartan.PhysicalTubeTransfer.NormalEmbedding 4 3 parametrize normal → Cartan.PhysicalOffsetRankData.RayDifferential parametrize normal

end Cartan.Spec
