import Cartan.Defs
import Cartan.Lib.WeakTraceBallApproximation

namespace Cartan.Spec

/-- On a ball with a triple-ball collar, mollify the principal field by positive averages. The sequence is globally smooth, converges uniformly on the working ball, and preserves symmetry, the given lower ellipticity constant and the given order-one Hölder jet bound there. -/
def weak_trace_ball_mollify_principal_preserving_ellipticity : Prop :=
  ∀ (dim : ℕ) (coeff : Cartan.PhysicalHessianEnergyCore.BallCoefficients dim) (center : Cartan.Vec dim) (radius lower bound : ℝ), 0 < radius → Metric.closedBall center (3 * radius) ⊆ Cartan.PhysicalSchauderAtlas.ball dim 2 → (∀ point ∈ Cartan.PhysicalSchauderAtlas.ball dim 2, ∀ direction, lower * ‖direction‖ ^ 2 ≤ inner ℝ (coeff.principal point direction) direction) → Cartan.EllipticRegularity.HolderJetBound (Cartan.PhysicalSchauderAtlas.ball dim 2) 1 (1 / 8) bound coeff.principal → ∃ approx : ℕ → Cartan.Vec dim → Cartan.Vec dim →L[ℝ] Cartan.Vec dim, (∀ index, ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) (approx index)) ∧ (∀ index, ∀ point ∈ Metric.ball center radius, ∀ first second, inner ℝ (approx index point first) second = inner ℝ first (approx index point second)) ∧ (∀ index, ∀ point ∈ Metric.ball center radius, ∀ direction, lower * ‖direction‖ ^ 2 ≤ inner ℝ (approx index point direction) direction) ∧ (∀ index, Cartan.EllipticRegularity.HolderJetBound (Metric.ball center radius) 1 (1 / 8) bound (approx index)) ∧ TendstoUniformlyOn approx coeff.principal Filter.atTop (Metric.ball center radius)

end Cartan.Spec
