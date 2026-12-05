import Cartan.Defs
import Cartan.Lib.PhysicalRadialArea

namespace Cartan.Spec

/-- The integrable mixed radial mean Hessian defines a symmetric bilinear form on signed heights whose values are the specified chamber integrals. -/
def physical_radial_area_bilinear_realization : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)), (k = 4 ∨ k = 6) → Cartan.PhysicalSignedTube.SignedTube k center normal → Cartan.PhysicalChamberForms.ChamberBounds k center → ∀ model : Cartan.PhysicalDistanceMassForms.FiberModel k, Cartan.PhysicalDistanceMassForms.ModelAgrees model center → ∀ height : Cartan.PhysicalDistanceMassForms.SignedHeight k center, Cartan.PhysicalDistanceHomotopy.Gate k center height.val (1 / 2000) → (∀ left right : Cartan.PhysicalDistanceMassForms.SignedHeight k center, Cartan.PhysicalRadialArea.ChamberIntegrable k center (Cartan.PhysicalRadialArea.meanField model height left right)) → ∃ form : Cartan.PhysicalDistanceMassForms.SignedHeight k center →ₗ[ℝ] Cartan.PhysicalDistanceMassForms.SignedHeight k center →ₗ[ℝ] ℝ, (∀ left right, form left right = Cartan.PhysicalRadialArea.meanPair model height left right) ∧ ∀ left right, form left right = form right left

end Cartan.Spec
