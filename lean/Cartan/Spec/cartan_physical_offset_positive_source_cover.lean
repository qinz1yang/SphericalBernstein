import Cartan.Defs
import Cartan.Lib.PhysicalOffsetRankData

namespace Cartan.Spec

/-- For positive axial dimension every source foot, or its matrix reflection, is a rotated sample of the closed positive chamber with a unit axial vector. -/
def cartan_physical_offset_positive_source_cover : Prop :=
  ∀ (dim : ℕ), 0 < dim → Cartan.PhysicalOffsetRankData.SourceCover dim

end Cartan.Spec
