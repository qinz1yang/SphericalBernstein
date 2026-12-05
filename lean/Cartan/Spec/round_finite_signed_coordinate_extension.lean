import Cartan.Defs
import Cartan.Lib.PhysicalTubeTransfer

namespace Cartan.Spec

/-- Invert the radially thickened ray map and extend its angle coordinate by a cutoff. The ambient C³ extension agrees with the angle on the smaller collar including nearby radial scales. -/
def round_finite_signed_coordinate_extension : Prop :=
  ∀ (k : ℕ) (base : Cartan.PhysicalTubeTransfer.Parametrization k) (normal : Cartan.PhysicalTubeTransfer.AmbientField k), Cartan.PhysicalTubeTransfer.NormalEmbedding 4 3 base normal → Set.InjOn (Cartan.PhysicalSignedTube.rayMap base normal) (Cartan.PhysicalTubeTransfer.slab k) → Cartan.PhysicalTubeTransfer.FullRank base normal → ∃ distance : Cartan.Vec (k + 6) → ℝ, ContDiff ℝ 3 distance ∧ ∀ (foot : Cartan.Sphere (k + 4)) (angle scale : ℝ), |angle| < 1 / 4096 → 3 / 4 < scale → scale < 5 / 4 → distance (scale • Cartan.PhysicalSignedTube.rayMap base normal (foot, angle)) = angle

end Cartan.Spec
