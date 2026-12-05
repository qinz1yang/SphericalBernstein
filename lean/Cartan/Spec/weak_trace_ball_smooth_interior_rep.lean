import Cartan.Defs
import Cartan.Lib.WeakTraceBallApproximation

namespace Cartan.Spec

/-- For smooth elliptic data, every Sobolev solution on an open ball has an interior smooth representative solving the equation classically. Its gradient represents the supplied weak gradient almost everywhere. -/
def weak_trace_ball_smooth_interior_rep : Prop :=
  ∀ (dim : ℕ), 2 < dim → ∀ (center : Cartan.Vec dim) (radius lower bound : ℝ) (data : Cartan.WeakTraceBallApproximation.SmoothData dim) (value : Cartan.Vec dim → ℝ) (derivative : Cartan.Vec dim → Cartan.Vec dim), 0 < radius → 0 < lower → Cartan.WeakTraceBallApproximation.Control (Metric.ball center radius) lower bound data → Cartan.WeakTraceBallApproximation.WeakSolutionOn (Metric.ball center radius) data value derivative → ∃ field : Cartan.Vec dim → ℝ, Cartan.WeakTraceBallApproximation.ClassicalOn (Metric.ball center radius) data field ∧ Cartan.WeakTraceBallApproximation.RepresentsOn (Metric.ball center radius) value derivative field

end Cartan.Spec
