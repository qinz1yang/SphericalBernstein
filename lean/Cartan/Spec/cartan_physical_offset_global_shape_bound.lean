import Cartan.Defs
import Cartan.Lib.PhysicalOffsetRankData

namespace Cartan.Spec

/-- For `dim = 4` or `dim = 6`, assume `physicalBounds`, `CenterFrame`, the closed positive source cover up to reflection, position equivariance under reflection, and the chamber energy estimate. Then the norm of the normal differential is at most 67 times the norm of the position differential at every foot and tangent velocity. -/
def cartan_physical_offset_global_shape_bound : Prop :=
  ∀ (dim : ℕ) (center : Cartan.PhysicalCenter) (parametrize : Cartan.PhysicalTubeTransfer.Parametrization dim) (normal : Cartan.PhysicalTubeTransfer.AmbientField dim), (dim = 4 ∨ dim = 6) → Cartan.physicalBounds dim center → Cartan.PhysicalTubeTransfer.CenterFrame dim center parametrize normal → Cartan.PhysicalOffsetRankData.SourceCover dim → (∀ foot : Cartan.Sphere (dim + 4), (parametrize (Cartan.PhysicalOffsetRankData.reflectFoot foot)).val = Cartan.reflection dim (parametrize foot).val) → Cartan.PhysicalOffsetRankData.ChamberEnergyBound center parametrize normal → Cartan.PhysicalTubeTransfer.ShapeBound parametrize normal 67

end Cartan.Spec
