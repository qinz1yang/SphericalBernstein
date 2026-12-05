import Cartan.Defs
import Cartan.Lib.WeakTraceBallApproximation

namespace Cartan.Spec

/-- A uniformly coercive approximation on an interior ball admits weak solutions whose values and weak gradients belong to L² there at every index. Their scalar L² norms are uniformly bounded, and both sequences converge in L² to the given weak pair. -/
def weak_trace_ball_variational_replacements : Prop :=
  ∀ (dim : ℕ), 2 < dim → ∀ (coeff : Cartan.PhysicalHessianEnergyCore.BallCoefficients dim) (load value : Cartan.Vec dim → ℝ) (derivative : Cartan.Vec dim → Cartan.Vec dim) (center : Cartan.Vec dim) (radius lower bound : ℝ) (data : ℕ → Cartan.WeakTraceBallApproximation.SmoothData dim), 0 < radius → 0 < lower → Metric.closedBall center radius ⊆ Cartan.PhysicalSchauderAtlas.ball dim 2 → 8 * radius ^ 2 * bound ≤ lower → Cartan.WeakTraceBallApproximation.ApproximationOn (Metric.ball center radius) coeff load lower bound data → Cartan.PhysicalWeakTraceLimit.WeakPair 2 value derivative → Cartan.PhysicalWeakTraceLimit.WeakEquation coeff load value derivative → ∃ (values : ℕ → Cartan.Vec dim → ℝ) (derivatives : ℕ → Cartan.Vec dim → Cartan.Vec dim) (mass : ℝ), (∀ index, Cartan.WeakTraceBallApproximation.WeakSolutionOn (Metric.ball center radius) (data index) (values index) (derivatives index)) ∧ (∀ index, MeasureTheory.eLpNorm (values index) 2 (MeasureTheory.volume.restrict (Metric.ball center radius)) ≤ ENNReal.ofReal mass) ∧ Cartan.WeakTraceBallApproximation.PairLimit (Metric.ball center radius) values derivatives value derivative

end Cartan.Spec
