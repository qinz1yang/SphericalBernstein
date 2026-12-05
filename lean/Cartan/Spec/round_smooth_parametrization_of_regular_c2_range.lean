import Cartan.Defs
import Cartan.Lib.RoundNormalTube

namespace Cartan.Spec

/-- A C² embedding of the standard sphere with smooth embedded image admits a smooth embedding of the same standard sphere with exactly the same range. -/
def round_smooth_parametrization_of_regular_c2_range : Prop :=
  ∀ (dim : ℕ) (rough : Cartan.Sphere dim → Cartan.Sphere (dim + 1)), Manifold.IsSmoothEmbedding (modelWithCornersSelf ℝ (Cartan.Vec dim)) (modelWithCornersSelf ℝ (Cartan.Vec (dim + 1))) 2 rough → Cartan.Round.Regular dim (Cartan.Round.inSpace (Set.range rough)) → ∃ endpoint : Cartan.Sphere dim → Cartan.Sphere (dim + 1), Cartan.Round.Embedding (dim := dim) endpoint ∧ Set.range endpoint = Set.range rough

end Cartan.Spec
