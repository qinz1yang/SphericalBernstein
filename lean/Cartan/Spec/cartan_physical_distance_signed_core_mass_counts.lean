import Cartan.Defs
import Cartan.Lib.PhysicalDistanceMassForms

namespace Cartan.Spec

/-- The calibrated chamber mass pairing is bilinear and nonnegative on the signed height space. The two shifted counts on compactly supported smooth chamber tests transfer to this space. -/
def cartan_physical_distance_signed_core_mass_counts : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)), (k = 4 ∨ k = 6) → Cartan.PhysicalSignedTube.SignedTube k center normal → Cartan.PhysicalChamberForms.ChamberBounds k center → Cartan.Spectral.IndexAtMost (Cartan.PhysicalChamberForms.form k center (257 / 255) 2) 2 → Cartan.Spectral.HasNegativePlane (Cartan.PhysicalChamberForms.form k center (255 / 257) (-2)) 2 → ∃ mass : Cartan.PhysicalDistanceMassForms.SignedHeight k center →ₗ[ℝ] Cartan.PhysicalDistanceMassForms.SignedHeight k center →ₗ[ℝ] ℝ, (∀ left right, mass left right = Cartan.PhysicalDistanceMassForms.massPair left right) ∧ (∀ v, 0 ≤ mass v v) ∧ Cartan.Spectral.IndexAtMost (fun v => Cartan.PhysicalDistanceMassForms.gradientEnergy v - (257 / 255) * Cartan.PhysicalDistanceMassForms.potentialEnergy v - 2 * mass v v) 2 ∧ Cartan.Spectral.HasNegativePlane (fun v => Cartan.PhysicalDistanceMassForms.gradientEnergy v - (255 / 257) * Cartan.PhysicalDistanceMassForms.potentialEnergy v + 2 * mass v v) 2

end Cartan.Spec
