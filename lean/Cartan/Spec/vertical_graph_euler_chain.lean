import Cartan.Defs
import Cartan.Lib.ContactMeridianPullback

namespace Cartan.Spec

/-- If a scalar Lagrangian is the pullback of a first-jet density through a smooth height chart up to a nonzero constant, this constant scales its value and its Euler numerator. The scaled numerator is the negative parametric residual evaluated on the angle velocity. -/
def vertical_graph_euler_chain : Prop :=
  ∀ (tube : Cartan.ContactMeridianPullback.Tube) (lag : Cartan.ContactMeridianPullback.Lagrangian) (area : Cartan.PlaneParametricEulerEquation.Jet → ℝ) (scale : ℝ), scale ≠ 0 → ∀ (height : Cartan.Field ℝ) (site : ℝ × ℝ), let angle := height site.1 site.2; let field := Function.uncurry (Cartan.ContactMeridianPullback.graph tube height); ContDiffAt ℝ 2 (fun input : (ℝ × ℝ) × ℝ => tube input.1.1 input.1.2 input.2) (site, angle) → ContDiffAt ℝ 2 (Function.uncurry height) site → ContDiffAt ℝ 2 area (Cartan.PlaneParametricEulerEquation.jet field site) → Filter.Eventually (fun base : ℝ × ℝ => ∀ value slopeTime slopeLabel : ℝ, area (Cartan.ContactMeridianPullback.tubeJet tube base.1 base.2 value slopeTime slopeLabel) = scale * lag base.1 base.2 value slopeTime slopeLabel) (nhds site) → area (Cartan.PlaneParametricEulerEquation.jet field site) = scale * Cartan.ContactMeridianPullback.graphValue lag height site.1 site.2 ∧ scale * Cartan.ContactMeridianPullback.eulerNumerator lag height site.1 site.2 = -(Cartan.PlaneParametricEulerEquation.residual area field site (deriv (tube site.1 site.2) angle))

end Cartan.Spec
