import Cartan.Defs
import Cartan.Lib.EquatorNormalVariation

namespace Cartan.Spec

/-- The time derivative at zero of a jointly smooth ambient height is smooth along every regular patch of the surface. -/
def round_height_speed_smooth_along : Prop :=
  ∀ (dim amb : ℕ) (surface : Set (Cartan.Vec amb)) (height : ℝ × Cartan.Vec amb → ℝ), (∀ point ∈ surface, ContDiffAt ℝ Cartan.Round.smoothOrder height (0, point)) → Cartan.Round.SmoothAlong dim surface (Cartan.Polar.equatorHeightSpeed height)

end Cartan.Spec
