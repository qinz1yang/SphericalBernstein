import Cartan.Defs
import Cartan.Lib.PhysicalTubeTransfer

namespace Cartan.Spec

/-- The fitted physical angle realizes a signed normal graph on the base. Its sampled embedding is C4, its equivariant unit normal is C3 along the image and agrees with the prescribed compact normal, its height is at most 17/1000 in magnitude, and its normal pairing with the base ray is at least 3/4. -/
def cartan_physical_signed_graph_frame : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (base : Cartan.PhysicalTubeTransfer.Parametrization k) (baseNormal : Cartan.PhysicalTubeTransfer.AmbientField k), (k = 4 ∨ k = 6) → Cartan.baseBounds k center → Cartan.physicalBounds k center → Cartan.PhysicalTubeTransfer.BaseFrame k center base baseNormal → Cartan.Round.TubeCoordinates (Set.range base) baseNormal (Real.arctan (1 / 49)) → ∃ (parametrize : Cartan.PhysicalTubeTransfer.Parametrization k) (normal : Cartan.PhysicalTubeTransfer.AmbientField k), Cartan.PhysicalTubeTransfer.CenterFrame k center parametrize normal ∧ Cartan.PhysicalTubeTransfer.TransverseGraph base baseNormal parametrize normal

end Cartan.Spec
