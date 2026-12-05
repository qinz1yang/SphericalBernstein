import Cartan.Defs
import Cartan.Lib.PhysicalDistanceMassForms

namespace Cartan.Spec

/-- The calibrated integral of the product of signed heights defines a bilinear form with nonnegative diagonal. -/
def cartan_signed_mass_pair_linear_nonneg : Prop :=
  ∀ (dim : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (dim + 6) → Cartan.Vec (dim + 6)), (dim = 4 ∨ dim = 6) → Cartan.PhysicalSignedTube.SignedTube dim center normal → Cartan.PhysicalChamberForms.ChamberBounds dim center → ∃ mass : Cartan.PhysicalDistanceMassForms.SignedHeight dim center →ₗ[ℝ] Cartan.PhysicalDistanceMassForms.SignedHeight dim center →ₗ[ℝ] ℝ, (∀ left right, mass left right = Cartan.PhysicalDistanceMassForms.massPair left right) ∧ (∀ height, 0 ≤ mass height height)

end Cartan.Spec
