import Cartan.Defs
import Cartan.Lib.PhysicalTubeTransfer

namespace Cartan.Spec

/-- The full differential of the Euclidean-valued normal ray map of a smooth normally framed embedding is injective throughout the open strip of radius arctan(1/49) when the normal derivative has relative bound 48. -/
def round_bounded_shape_ray_rank : Prop :=
  ∀ (k : ℕ) (base : Cartan.PhysicalTubeTransfer.Parametrization k) (normal : Cartan.PhysicalTubeTransfer.AmbientField k), Cartan.PhysicalTubeTransfer.NormalEmbedding Cartan.Round.smoothOrder Cartan.Round.smoothOrder base normal → Cartan.PhysicalTubeTransfer.ShapeBound base normal 48 → ∀ pair : Cartan.Sphere (k + 4) × ℝ, |pair.2| < Real.arctan (1 / 49) → Function.Injective (mfderiv ((modelWithCornersSelf ℝ (Cartan.Vec (k + 4))).prod (modelWithCornersSelf ℝ ℝ)) (modelWithCornersSelf ℝ (Cartan.Vec (k + 6))) (Cartan.PhysicalSignedTube.rayMap base normal) pair)

end Cartan.Spec
