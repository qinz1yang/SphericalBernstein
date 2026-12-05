import Cartan.Defs
import Cartan.Lib.PhysicalSignedTube
import Cartan.Lib.PhysicalChamberForms

namespace Cartan.Spec

/-- In positive axial dimension, a physical signed tube makes its four-coordinate physical section twice continuously differentiable on the open chamber, including at interior spline knots. The section has norm one at every interior point. -/
def cartan_physical_chamber_section_two_jet : Prop :=
  ∀ (dim : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (dim + 6) → Cartan.Vec (dim + 6)), 0 < dim → Cartan.PhysicalSignedTube.SignedTube dim center normal → ContDiffOn ℝ 2 (fun pair : ℝ × ℝ => Cartan.physicalPoint center pair.1 pair.2) Cartan.PhysicalChamberForms.chamber ∧ ∀ beta label, Cartan.interior beta label → ‖Cartan.physicalPoint center beta label‖ = 1

end Cartan.Spec
