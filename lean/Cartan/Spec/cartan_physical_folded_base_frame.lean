import Cartan.Defs
import Cartan.Lib.PhysicalTubeTransfer

namespace Cartan.Spec

/-- The folded base pair extends on the standard sphere to a smooth embedding and its smooth unit hypersurface normal. Both agree with the closed ordered samples, and the normal differential has norm at most 48 relative to the induced metric. -/
def cartan_physical_folded_base_frame : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter), (k = 4 ∨ k = 6) → Cartan.baseBounds k center → ∃ (base : Cartan.PhysicalTubeTransfer.Parametrization k) (baseNormal : Cartan.PhysicalTubeTransfer.AmbientField k), Cartan.PhysicalTubeTransfer.BaseFrame k center base baseNormal

end Cartan.Spec
