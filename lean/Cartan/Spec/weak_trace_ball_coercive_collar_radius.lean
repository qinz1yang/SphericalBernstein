import Cartan.Defs
import Cartan.Lib.WeakTraceBallApproximation

namespace Cartan.Spec

/-- Choose a positive radius with a closed triple-ball collar inside the ambient ball and with the required Poincaré absorption margin. -/
def weak_trace_ball_coercive_collar_radius : Prop :=
  ∀ (dim : ℕ) (center : Cartan.Vec dim) (lower bound : ℝ), center ∈ Metric.closedBall (0 : Cartan.Vec dim) (3 / 2) → 0 < lower → 0 ≤ bound → ∃ radius : ℝ, 0 < radius ∧ Metric.closedBall center radius ⊆ Cartan.PhysicalSchauderAtlas.ball dim 2 ∧ Metric.closedBall center (3 * radius) ⊆ Cartan.PhysicalSchauderAtlas.ball dim 2 ∧ 8 * radius ^ 2 * bound ≤ lower

end Cartan.Spec
