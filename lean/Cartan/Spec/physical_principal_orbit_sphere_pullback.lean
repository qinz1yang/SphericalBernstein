import Cartan.Defs
import Cartan.Lib.PhysicalGraphChamberProfile
import Cartan.Lib.FoldedEndpointOrbits

namespace Cartan.Spec

/-- For any meridian and positive axial dimension, the sphere preimage of its ambient principal orbits is the union of its positive sphere samples and their reflections. -/
def physical_principal_orbit_sphere_pullback : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ meridian : Cartan.Field (Cartan.Vec 4), (Subtype.val : Cartan.Sphere (k + 5) → Cartan.Vec (k + 6)) ⁻¹' (Cartan.PhysicalGraphChamberProfile.principalSet k meridian) = Cartan.FoldedEndpointOrbits.signedSamples k meridian

end Cartan.Spec
