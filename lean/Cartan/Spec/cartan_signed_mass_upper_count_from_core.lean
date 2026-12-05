import Cartan.Defs
import Cartan.Spec.cartan_signed_section_weighted_core_approx

namespace Cartan.Spec

/-- Using section regularity and density, the chamber index cap transfers to the upper shifted form on signed heights by approximating a basis of any proposed negative three-plane. -/
def cartan_signed_mass_upper_count_from_core : Prop :=
  Cartan.Spec.cartan_signed_section_jet_seam_bounds → Cartan.Spec.cartan_signed_section_weighted_core_approx → ∀ (dim : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (dim + 6) → Cartan.Vec (dim + 6)), (dim = 4 ∨ dim = 6) → Cartan.PhysicalSignedTube.SignedTube dim center normal → Cartan.PhysicalChamberForms.ChamberBounds dim center → Cartan.Spectral.IndexAtMost (Cartan.PhysicalChamberForms.form dim center (257 / 255) 2) 2 → Cartan.Spectral.IndexAtMost (fun height : Cartan.PhysicalDistanceMassForms.SignedHeight dim center => Cartan.PhysicalDistanceMassForms.gradientEnergy height - (257 / 255) * Cartan.PhysicalDistanceMassForms.potentialEnergy height - 2 * Cartan.PhysicalDistanceMassForms.massPair height height) 2

end Cartan.Spec
