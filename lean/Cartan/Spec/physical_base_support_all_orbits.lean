import Cartan.Defs
import Cartan.Lib.PhysicalTubeTransfer
import Cartan.Lib.FoldedOrbitChordTransfer

namespace Cartan.Spec

/-- Ordered chord support, chamber order and the normal orbit bounds imply the weak bilateral chord inequality for every pair of actual base points, including pairs with the same ordered representative. -/
def physical_base_support_all_orbits : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (base : Cartan.PhysicalTubeTransfer.Parametrization k) (normal : Cartan.PhysicalTubeTransfer.AmbientField k), 0 < k → Cartan.PhysicalTubeTransfer.BaseFrame k center base normal → Cartan.PhysicalTubeTransfer.OrderedSupport center → (∀ site ∈ Cartan.PhysicalChamberOrbitChords.box, let point := (Cartan.physicalFrame center site.1 site.2).1; Cartan.FoldedOrbitChordTransfer.Sorted point ∧ 0 ≤ point 2) → (∀ site ∈ Cartan.PhysicalChamberOrbitChords.box, let frame := Cartan.physicalFrame center site.1 site.2; |frame.2 2| ≤ 48 * |frame.1 2| ∧ ∀ row col : Fin 3, |Cartan.Polar.eigenvalues frame.2 row - Cartan.Polar.eigenvalues frame.2 col| ≤ 48 * |Cartan.Polar.eigenvalues frame.1 row - Cartan.Polar.eigenvalues frame.1 col|) → ∀ first second : Cartan.Sphere (k + 4), let point := (base first).val; let chord := (base second).val - point; 2 * |inner ℝ (normal point) chord| ≤ 49 * ‖chord‖ ^ 2

end Cartan.Spec
