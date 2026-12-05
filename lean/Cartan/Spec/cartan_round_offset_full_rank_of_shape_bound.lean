import Cartan.Defs
import Cartan.Lib.PhysicalOffsetRankData

namespace Cartan.Spec

/-- Assume the normal differential bound of 67 and the full ray differential data, including an injective position differential and the product formula with a unit time direction perpendicular to both spatial differential images. Then the ray map differential is injective on the full product tangent space throughout the closed strip of radius 1/1024. -/
def cartan_round_offset_full_rank_of_shape_bound : Prop :=
  ∀ (dim : ℕ) (parametrize : Cartan.PhysicalTubeTransfer.Parametrization dim) (normal : Cartan.PhysicalTubeTransfer.AmbientField dim), Cartan.PhysicalTubeTransfer.ShapeBound parametrize normal 67 → Cartan.PhysicalOffsetRankData.RayDifferential parametrize normal → Cartan.PhysicalTubeTransfer.FullRank parametrize normal

end Cartan.Spec
