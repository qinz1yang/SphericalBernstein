import Cartan.Defs
import Cartan.Lib.WeakTraceBallDirichlet

namespace Cartan.Spec

/-- The small-ball condition gives one positive coercivity constant for every controlled datum, measured in the sum of the scalar and gradient L² norms on compactly supported smooth tests. -/
def weak_trace_replacement_ball_coercivity : Prop :=
  ∀ (dim : ℕ), 0 < dim → ∀ (center : Cartan.Vec dim) (radius lower bound : ℝ), 0 < radius → 0 < lower → 8 * radius ^ 2 * bound ≤ lower → ∃ constant : ℝ, 0 < constant ∧ ∀ datum : Cartan.WeakTraceBallApproximation.SmoothData dim, Cartan.WeakTraceBallApproximation.Control (Metric.ball center radius) lower bound datum → Cartan.WeakTraceBallDirichlet.CoerciveOnTests (Metric.ball center radius) datum constant

end Cartan.Spec
