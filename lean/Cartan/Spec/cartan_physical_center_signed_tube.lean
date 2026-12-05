import Cartan.Defs
import Cartan.Lib.PhysicalSignedTube

namespace Cartan.Spec

/-- The folded physical parametrization of the standard sphere has the rotation-equivariant, reflection-reversing unit normal specified by its regular meridian. Its normal exponential is injective and immersive on the closed strip of radius 1/1024. -/
def cartan_physical_center_signed_tube : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter), (k = 4 ∨ k = 6) → Cartan.baseBounds k center → Cartan.baseChord k center → Cartan.physicalBounds k center → ∃ normal, Cartan.PhysicalSignedTube.SignedTube k center normal

end Cartan.Spec
