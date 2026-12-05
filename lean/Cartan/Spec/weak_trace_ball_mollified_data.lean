import Cartan.Defs
import Cartan.Lib.WeakTraceBallApproximation

namespace Cartan.Spec

/-- About each point of the closed inner ball, choose a ball and smooth approximations of the principal coefficient, potential and load. They converge uniformly there with common ellipticity and Hölder jet bounds, and the radius makes the potential absorbable by Poincaré's inequality. -/
def weak_trace_ball_mollified_data : Prop :=
  ∀ (dim : ℕ), 2 < dim → ∀ (coeff : Cartan.PhysicalHessianEnergyCore.BallCoefficients dim) (load : Cartan.Vec dim → ℝ) (loadBound : ℝ), Cartan.EllipticRegularity.HolderJetBound (Cartan.PhysicalSchauderAtlas.ball dim 2) 0 (1 / 8) loadBound load → ∀ center ∈ Metric.closedBall (0 : Cartan.Vec dim) (3 / 2), ∃ (radius lower bound : ℝ) (data : ℕ → Cartan.WeakTraceBallApproximation.SmoothData dim), 0 < radius ∧ 0 < lower ∧ Metric.closedBall center radius ⊆ Cartan.PhysicalSchauderAtlas.ball dim 2 ∧ 8 * radius ^ 2 * bound ≤ lower ∧ Cartan.WeakTraceBallApproximation.ApproximationOn (Metric.ball center radius) coeff load lower bound data

end Cartan.Spec
