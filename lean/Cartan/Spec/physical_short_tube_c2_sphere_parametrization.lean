import Cartan.Defs
import Cartan.Lib.PhysicalSchauderVariation

namespace Cartan.Spec

/-- Every ambient C² height strictly inside the signed tube gives a C² embedding of the standard sphere whose range is its specified normal graph. -/
def physical_short_tube_c2_sphere_parametrization : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)), Cartan.PhysicalSignedTube.SignedTube k center normal → ∀ height : Cartan.PhysicalDistanceHomotopy.Height k, ContDiff ℝ 2 height → Cartan.PhysicalSchauderVariation.inTube k center height → ∃ rough : Cartan.Sphere (k + 4) → Cartan.Sphere (k + 5), Manifold.IsSmoothEmbedding (modelWithCornersSelf ℝ (Cartan.Vec (k + 4))) (modelWithCornersSelf ℝ (Cartan.Vec (k + 5))) 2 rough ∧ Set.range rough = Cartan.Round.graph (Cartan.PhysicalSignedTube.surface k center) normal height

end Cartan.Spec
