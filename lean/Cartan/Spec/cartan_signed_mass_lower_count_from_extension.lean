import Cartan.Defs
import Cartan.Lib.PhysicalDistanceMassForms

namespace Cartan.Spec

/-- Extending compactly supported chamber tests by orbit invariance and odd reflection transfers the lower shifted negative two-plane to signed ambient heights. -/
def cartan_signed_mass_lower_count_from_extension : Prop :=
  ∀ (dim : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (dim + 6) → Cartan.Vec (dim + 6)), (dim = 4 ∨ dim = 6) → Cartan.PhysicalSignedTube.SignedTube dim center normal → Cartan.PhysicalChamberForms.ChamberBounds dim center → Cartan.Spectral.HasNegativePlane (Cartan.PhysicalChamberForms.form dim center (255 / 257) (-2)) 2 → Cartan.Spectral.HasNegativePlane (fun height : Cartan.PhysicalDistanceMassForms.SignedHeight dim center => Cartan.PhysicalDistanceMassForms.gradientEnergy height - (255 / 257) * Cartan.PhysicalDistanceMassForms.potentialEnergy height + 2 * Cartan.PhysicalDistanceMassForms.massPair height height) 2

end Cartan.Spec
