import Cartan.Defs
import Cartan.Lib.PhysicalSchauderVariation

namespace Cartan.Spec

/-- In a full-dimensional center patch the square-root Gram density is twice continuously differentiable on the open height strip, for every slope. -/
def schauder_tube_density_regular : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)), Cartan.PhysicalSignedTube.SignedTube k center normal → ∀ patch : Cartan.PhysicalSchauderAtlas.Patch (k + 4) (k + 6) (Cartan.PhysicalDistanceSchauder.centerSet k center), ContDiffOn ℝ 2 (Cartan.PhysicalSchauderAtlas.density patch.chart normal) (Cartan.PhysicalSchauderVariation.jetStrip (Cartan.PhysicalSchauderAtlas.ball (k + 4) 2))

end Cartan.Spec
