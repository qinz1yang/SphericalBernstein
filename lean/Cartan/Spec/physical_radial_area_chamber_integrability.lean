import Cartan.Defs
import Cartan.Lib.PhysicalRadialArea

namespace Cartan.Spec

/-- Each signed test has a uniformly bounded lifted jet on the regular chamber. The density times each mixed radial mean Hessian is integrable on that chamber. -/
def physical_radial_area_chamber_integrability : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)), (k = 4 ∨ k = 6) → Cartan.PhysicalSignedTube.SignedTube k center normal → Cartan.PhysicalChamberForms.ChamberBounds k center → ∀ model : Cartan.PhysicalDistanceMassForms.FiberModel k, Cartan.PhysicalDistanceMassForms.ModelAgrees model center → ∀ height : Cartan.PhysicalDistanceMassForms.SignedHeight k center, Cartan.PhysicalDistanceHomotopy.Gate k center height.val (1 / 2000) → (∀ test : Cartan.PhysicalDistanceMassForms.SignedHeight k center, ∃ bound : ℝ, ∀ beta label, Cartan.interior beta label → ‖model.jet center test.val beta label‖ ≤ bound) ∧ ∀ left right : Cartan.PhysicalDistanceMassForms.SignedHeight k center, Cartan.PhysicalRadialArea.ChamberIntegrable k center (Cartan.PhysicalRadialArea.meanField model height left right)

end Cartan.Spec
