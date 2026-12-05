import Cartan.Defs
import Cartan.Lib.MovingAngularTubeJets

namespace Cartan.Spec

/-- A bound P<1 on intrinsic graph slope gives the center dual-metric bound (1+2Kh)P/(1−P) on the height differential for every direction, with arbitrary label velocity and slice dimension. -/
def angular_graph_center_differential_bound : Prop :=
  ∀ (dim : ℕ) (tube : Cartan.AngularCylinder.AngularTube dim) (base : Cartan.AngularCylinder.Point dim) (height : Cartan.AngularCylinder.Point dim → ℝ) (curvature heightBound slope : ℝ), base ∈ tube.patch → ContDiffAt ℝ 1 height base → |height base| < tube.radius → |height base| ≤ heightBound → 0 ≤ curvature → 0 ≤ slope → slope < 1 → (∀ vec, ‖Cartan.AngularCylinder.angularDiff tube.normal base vec‖ ≤ curvature * ‖Cartan.AngularCylinder.angularDiff tube.center base vec‖) → (∀ vec, |Cartan.AngularCylinder.angularDiff tube.normalSpeed base vec| ≤ curvature * ‖Cartan.AngularCylinder.angularDiff tube.center base vec‖) → tube.metricBound height base slope → ∀ vec, |fderiv ℝ height base vec| ≤ ((1 + 2 * curvature * heightBound) * slope / (1 - slope)) * Cartan.AngularCylinder.length (fderiv ℝ (fun label => tube.ray label 0) base vec)

end Cartan.Spec
