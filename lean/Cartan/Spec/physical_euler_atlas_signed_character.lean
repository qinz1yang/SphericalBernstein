import Cartan.Defs
import Cartan.Lib.PhysicalEulerAtlas

namespace Cartan.Spec

/-- For a signed C2 height strictly inside the tube, the cutoff sum of the normalized chart Euler densities has the normal character on the center. -/
def physical_euler_atlas_signed_character : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)), (k = 4 ∨ k = 6) → Cartan.PhysicalSignedTube.SignedTube k center normal → ∀ (atlas : Cartan.PhysicalSchauderAtlas.Atlas (k + 4) (k + 6) (Cartan.PhysicalDistanceSchauder.centerSet k center)) (time : ℝ) (height : Cartan.PhysicalDistanceHomotopy.Height k), Cartan.PhysicalDistanceHomotopy.SignedC2 k center height → (∀ point ∈ Cartan.PhysicalDistanceSchauder.centerSet k center, |height point| < 1 / 1024) → Cartan.PhysicalDistanceSchauder.SignedTrace k center (Cartan.PhysicalEulerAtlas.field atlas normal time height)

end Cartan.Spec
