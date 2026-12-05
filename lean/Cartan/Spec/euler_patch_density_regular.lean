import Cartan.Defs
import Cartan.Lib.EulerHolderTaylor

namespace Cartan.Spec

/-- The normal ray immersion gives a positive Gram density in every patch for every short height and arbitrary slope. Every pure fiber derivative of that density has two joint continuous derivatives on the short jet domain. -/
def euler_patch_density_regular : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)), Cartan.PhysicalSignedTube.SignedTube k center normal → ∀ patch : Cartan.PhysicalSchauderAtlas.Patch (k + 4) (k + 6) (Cartan.PhysicalDistanceSchauder.centerSet k center), Cartan.EulerHolderTaylor.HasRegularDensity patch.chart normal

end Cartan.Spec
