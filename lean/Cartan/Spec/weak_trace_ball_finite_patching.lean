import Cartan.Defs
import Cartan.Lib.WeakTraceBallApproximation

namespace Cartan.Spec

/-- Local Hölder representatives of the same pair around every point of the closed radius-three-halves ball give one representative and a single order-two Hölder bound on its interior. -/
def weak_trace_ball_finite_patching : Prop :=
  ∀ (dim : ℕ) (value : Cartan.Vec dim → ℝ) (derivative : Cartan.Vec dim → Cartan.Vec dim), (∀ center ∈ Metric.closedBall (0 : Cartan.Vec dim) (3 / 2), ∃ (radius : ℝ) (field : Cartan.Vec dim → ℝ) (bound : ℝ), 0 < radius ∧ Cartan.EllipticRegularity.HolderJetBound (Metric.ball center radius) 2 (1 / 8) bound field ∧ Cartan.WeakTraceBallApproximation.RepresentsOn (Metric.ball center radius) value derivative field) → ∃ (field : Cartan.Vec dim → ℝ) (bound : ℝ), Cartan.EllipticRegularity.HolderJetBound (Cartan.PhysicalSchauderAtlas.ball dim (3 / 2)) 2 (1 / 8) bound field ∧ Cartan.WeakTraceBallApproximation.RepresentsOn (Cartan.PhysicalSchauderAtlas.ball dim (3 / 2)) value derivative field

end Cartan.Spec
