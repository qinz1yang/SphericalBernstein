import Cartan.Defs
import Cartan.Lib.PhysicalTubeTransfer
import Cartan.Lib.PhysicalChamberOrbitChords

namespace Cartan.Spec

/-- The sampled normal's axial coefficient and each matrix eigenvalue difference are bounded in absolute value by 48 times the corresponding absolute base coefficient or difference. The estimates include the collapsed orbits. -/
def physical_base_normal_orbit_bounds : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (base : Cartan.PhysicalTubeTransfer.Parametrization k) (normal : Cartan.PhysicalTubeTransfer.AmbientField k), 2 ≤ k → Cartan.PhysicalTubeTransfer.BaseFrame k center base normal → ∀ site ∈ Cartan.PhysicalChamberOrbitChords.box, let frame := Cartan.physicalFrame center site.1 site.2; |frame.2 2| ≤ 48 * |frame.1 2| ∧ ∀ row col : Fin 3, |Cartan.Polar.eigenvalues frame.2 row - Cartan.Polar.eigenvalues frame.2 col| ≤ 48 * |Cartan.Polar.eigenvalues frame.1 row - Cartan.Polar.eigenvalues frame.1 col|

end Cartan.Spec
