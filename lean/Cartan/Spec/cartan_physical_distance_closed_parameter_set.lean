import Cartan.Defs
import Cartan.Lib.PhysicalDistanceHomotopy

namespace Cartan.Spec

/-- The zero graph starts the homotopy. Compactness in finite center charts gives relative closedness of the parameter set for the weak equation and the closed height-gradient gate. -/
def cartan_physical_distance_closed_parameter_set : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)), (k = 4 ∨ k = 6) → Cartan.PhysicalSignedTube.SignedTube k center normal → Cartan.PhysicalChamberForms.ChamberBounds k center → (⟨0, le_rfl, zero_le_one⟩ : Set.Icc (0 : ℝ) 1) ∈ Cartan.PhysicalDistanceHomotopy.parameters k center ∧ IsClosed (Cartan.PhysicalDistanceHomotopy.parameters k center)

end Cartan.Spec
