import Cartan.Defs
import Cartan.Lib.PhysicalChamberForms

namespace Cartan.Spec

/-- The shared face means give index at most two on the smooth chamber core for each of the two lower comparison forms. The mass shifts are minus two and zero. -/
def cartan_physical_face_index_caps : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter), (k = 4 ∨ k = 6) → Cartan.PhysicalChamberForms.ChamberBounds k center → Cartan.physicalLower k center → Cartan.PhysicalChamberForms.UpperCounts k center

end Cartan.Spec
