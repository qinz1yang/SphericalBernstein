import Cartan.Defs
import Cartan.Lib.WeakTraceBallApproximation

namespace Cartan.Spec

/-- Mollify a scalar Hölder field on a ball with a triple-ball collar. The sequence is globally smooth, converges uniformly on the working ball, and preserves the given order-zero Hölder jet bound there. -/
def weak_trace_ball_mollify_scalar_preserving_holder : Prop :=
  ∀ (dim : ℕ) (field : Cartan.Vec dim → ℝ) (center : Cartan.Vec dim) (radius bound : ℝ), 0 < radius → Metric.closedBall center (3 * radius) ⊆ Cartan.PhysicalSchauderAtlas.ball dim 2 → Cartan.EllipticRegularity.HolderJetBound (Cartan.PhysicalSchauderAtlas.ball dim 2) 0 (1 / 8) bound field → ∃ approx : ℕ → Cartan.Vec dim → ℝ, (∀ index, ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) (approx index)) ∧ (∀ index, Cartan.EllipticRegularity.HolderJetBound (Metric.ball center radius) 0 (1 / 8) bound (approx index)) ∧ TendstoUniformlyOn approx field Filter.atTop (Metric.ball center radius)

end Cartan.Spec
