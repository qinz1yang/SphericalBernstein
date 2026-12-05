import Cartan.Defs
import Cartan.Lib.PhysicalRadialArea
import Cartan.Spec.parallel_area_radial_first_derivative

namespace Cartan.Spec

/-- The frozen area derivative at zero is minus the trace load. At a gated height it is the concrete radial mean paired with the height and test, minus that same load. -/
def physical_radial_area_first_variations : Prop :=
  Cartan.Spec.parallel_area_radial_first_derivative → ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)), (k = 4 ∨ k = 6) → Cartan.PhysicalSignedTube.SignedTube k center normal → Cartan.PhysicalChamberForms.ChamberBounds k center → ∀ model : Cartan.PhysicalDistanceMassForms.FiberModel k, Cartan.PhysicalDistanceMassForms.ModelAgrees model center → ∀ height : Cartan.PhysicalDistanceMassForms.SignedHeight k center, Cartan.PhysicalDistanceHomotopy.Gate k center height.val (1 / 2000) → (∀ test : Cartan.PhysicalDistanceMassForms.SignedHeight k center, ∃ bound : ℝ, ∀ beta label, Cartan.interior beta label → ‖model.jet center test.val beta label‖ ≤ bound) → ∀ test : Cartan.PhysicalDistanceMassForms.SignedHeight k center, Cartan.PhysicalRadialArea.ChamberIntegrable k center (Cartan.PhysicalRadialArea.meanField model height height test) → Cartan.PhysicalDistanceHomotopy.firstArea k center 0 test.val = -Cartan.PhysicalDistanceMassForms.traceLoad test ∧ Cartan.PhysicalDistanceHomotopy.firstArea k center height.val test.val = Cartan.PhysicalRadialArea.meanPair model height height test - Cartan.PhysicalDistanceMassForms.traceLoad test

end Cartan.Spec
