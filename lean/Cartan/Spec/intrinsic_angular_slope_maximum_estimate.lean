import Cartan.Defs
import Cartan.Lib.AngularProductCylinder

namespace Cartan.Spec

/-- The signed distance on a prescribed weighted-mean-curvature graph obeys the quantitative intrinsic slope estimate of Proposition 6, including the axial-face case. The cylinder dimensions, tube tensor bounds, forcing bounds, height bound and absorption scale are parameters. -/
def intrinsic_angular_slope_maximum_estimate : Prop :=
  ∀ (size : ℕ), 2 ≤ size → ∀ (graph : Cartan.AngularCylinder.LevelGraph size) (drift : ℝ → ℝ) (centerTrace quotient prescribed : Cartan.AngularCylinder.Point size → ℝ) (speed curvature thirdSize traceSize traceGrad force forceGrad height scale : ℝ), IsClosed graph.carrier → Cartan.AngularCylinder.admissibleDrift graph drift → Cartan.AngularCylinder.bindingDecay graph → Cartan.AngularCylinder.SlopeTubeBounds graph drift centerTrace quotient prescribed speed curvature thirdSize traceSize traceGrad force forceGrad → 1 ≤ speed → 1 ≤ curvature → 0 ≤ thirdSize → 0 ≤ traceSize → 0 ≤ traceGrad → 0 ≤ force → force ≤ 1 → 0 ≤ forceGrad → 0 ≤ height → 0 < scale → 2 * (traceSize + 4 * thirdSize + 17 * curvature ^ 2 + 3 * curvature) ≤ scale ^ 2 → scale ^ 2 * height ≤ curvature → (∀ point ∈ graph.carrier, graph.positivePairing point ∧ |graph.distance point| ≤ height ∧ graph.slope point ≤ 1 / 4) → ∀ point ∈ graph.carrier, graph.slope point ≤ (scale + 16 * curvature + 2 * traceGrad / scale ^ 2) * height + 2 * ((1 + speed) * forceGrad + 3 * curvature * force) / scale ^ 2 + Real.sqrt (2 * traceSize * height ^ 2 + 2 * (1 + speed) * force * height)

end Cartan.Spec
