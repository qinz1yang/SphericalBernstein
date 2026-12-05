import Cartan.Defs
import Cartan.Lib.PhysicalChordGauge

namespace Cartan.Spec

/-- If an ambient subset carries the full normalized restricted Hausdorff measure of a spherical surface, its sphere preimage has the same unnormalized spherical area as the surface in the matching dimension. -/
def physical_chord_principal_spherical_mass : Prop :=
  ∀ (k half : ℕ) (surface : Set (Cartan.Sphere (k + 5))) (principal : Set (Cartan.Vec (k + 6))), 2 * half = k + 4 → let ambient := Cartan.Round.inSpace surface; principal ⊆ ambient → (Cartan.PhysicalChordGauge.areaMeasure half ambient) (ambient ∩ principalᶜ) = 0 → Cartan.area surface = Cartan.area ((Subtype.val : Cartan.Sphere (k + 5) → Cartan.Vec (k + 6)) ⁻¹' principal)

end Cartan.Spec
