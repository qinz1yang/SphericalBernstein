import Cartan.Defs
import Cartan.Lib.PhysicalOffsetRankData

namespace Cartan.Spec

/-- Assume the position sampling identities and the `SourceCover` condition that every source foot or its matrix reflection has a closed positive sample. Then the position of a reflected foot equals the Cartan reflection of the original position. -/
def cartan_physical_offset_source_reflection : Prop :=
  ∀ (dim : ℕ) (center : Cartan.PhysicalCenter) (parametrize : Cartan.PhysicalTubeTransfer.Parametrization dim), Cartan.PhysicalOffsetRankData.SourceCover dim → Cartan.PhysicalTubeTransfer.Samples (Cartan.physicalPoint center) (fun foot => (parametrize foot).val) → ∀ foot : Cartan.Sphere (dim + 4), (parametrize (Cartan.PhysicalOffsetRankData.reflectFoot foot)).val = Cartan.reflection dim (parametrize foot).val

end Cartan.Spec
