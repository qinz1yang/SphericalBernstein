import Cartan.Defs
import Cartan.Lib.WeakTraceBallApproximation

namespace Cartan.Spec

/-- All smooth classical solutions with fixed ellipticity, coefficient and load bounds, and a fixed L² mass bound obey one interior order-two Schauder estimate with exponent exactly one eighth on the half ball. -/
def weak_trace_ball_smooth_l2_estimate : Prop :=
  ∀ (dim : ℕ), 2 < dim → ∀ (center : Cartan.Vec dim) (radius lower bound mass : ℝ), 0 < radius → 0 < lower → ∃ constant : ℝ, ∀ (data : Cartan.WeakTraceBallApproximation.SmoothData dim) (field : Cartan.Vec dim → ℝ), Cartan.WeakTraceBallApproximation.Control (Metric.ball center radius) lower bound data → Cartan.WeakTraceBallApproximation.ClassicalOn (Metric.ball center radius) data field → MeasureTheory.eLpNorm field 2 (MeasureTheory.volume.restrict (Metric.ball center radius)) ≤ ENNReal.ofReal mass → Cartan.EllipticRegularity.HolderJetBound (Metric.ball center (radius / 2)) 2 (1 / 8) constant field

end Cartan.Spec
