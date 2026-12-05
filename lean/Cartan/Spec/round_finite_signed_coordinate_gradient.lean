import Cartan.Defs
import Cartan.Lib.PhysicalTubeTransfer
import Mathlib.Analysis.Calculus.Gradient.Basic

namespace Cartan.Spec

/-- Differentiate the collar identity in the base, angular and radial directions. The ambient gradient at unit radius is the unit ray velocity. -/
def round_finite_signed_coordinate_gradient : Prop :=
  ∀ (k : ℕ) (base : Cartan.PhysicalTubeTransfer.Parametrization k) (normal : Cartan.PhysicalTubeTransfer.AmbientField k) (distance : Cartan.Vec (k + 6) → ℝ), Cartan.PhysicalTubeTransfer.NormalEmbedding 4 3 base normal → Cartan.PhysicalTubeTransfer.FullRank base normal → ContDiff ℝ 3 distance → (∀ (foot : Cartan.Sphere (k + 4)) (angle scale : ℝ), |angle| < 1 / 4096 → 3 / 4 < scale → scale < 5 / 4 → distance (scale • Cartan.PhysicalSignedTube.rayMap base normal (foot, angle)) = angle) → ∀ (foot : Cartan.Sphere (k + 4)) (angle : ℝ), |angle| < 1 / 4096 → gradient distance (Cartan.PhysicalSignedTube.rayMap base normal (foot, angle)) = Cartan.Round.normalDirection (base foot).val (normal (base foot).val) angle

end Cartan.Spec
