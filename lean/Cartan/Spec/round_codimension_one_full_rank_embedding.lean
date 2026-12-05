import Cartan.Defs
import Cartan.Lib.RoundNormalTube

namespace Cartan.Spec

/-- A smooth injective map between consecutive standard spheres with injective differential at every point is a smooth embedding in the manifold-chart sense. -/
def round_codimension_one_full_rank_embedding : Prop :=
  ∀ (dim : ℕ) (lift : Cartan.Sphere dim → Cartan.Sphere (dim + 1)), Function.Injective lift → (∀ point, ContMDiffAt (modelWithCornersSelf ℝ (Cartan.Vec dim)) (modelWithCornersSelf ℝ (Cartan.Vec (dim + 1))) Cartan.Round.smoothOrder lift point ∧ Function.Injective (mfderiv (modelWithCornersSelf ℝ (Cartan.Vec dim)) (modelWithCornersSelf ℝ (Cartan.Vec (dim + 1))) lift point)) → Cartan.Round.Embedding (dim := dim) lift

end Cartan.Spec
