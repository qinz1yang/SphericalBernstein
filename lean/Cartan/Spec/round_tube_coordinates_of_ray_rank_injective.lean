import Cartan.Defs
import Cartan.Lib.PhysicalTubeTransfer

namespace Cartan.Spec

/-- On an open strip of a prescribed positive radius, an injective normal ray map with injective differential gives a relatively open image in the sphere and smooth foot and signed-distance functions there. -/
def round_tube_coordinates_of_ray_rank_injective : Prop :=
  ∀ (k : ℕ) (base : Cartan.PhysicalTubeTransfer.Parametrization k) (normal : Cartan.PhysicalTubeTransfer.AmbientField k) (radius : ℝ), 0 < radius → Cartan.PhysicalTubeTransfer.NormalEmbedding Cartan.Round.smoothOrder Cartan.Round.smoothOrder base normal → Set.InjOn (Cartan.PhysicalSignedTube.rayMap base normal) {pair : Cartan.Sphere (k + 4) × ℝ | |pair.2| < radius} → (∀ pair : Cartan.Sphere (k + 4) × ℝ, |pair.2| < radius → Function.Injective (mfderiv ((modelWithCornersSelf ℝ (Cartan.Vec (k + 4))).prod (modelWithCornersSelf ℝ ℝ)) (modelWithCornersSelf ℝ (Cartan.Vec (k + 6))) (Cartan.PhysicalSignedTube.rayMap base normal) pair)) → Cartan.Round.TubeCoordinates (Set.range base) normal radius

end Cartan.Spec
