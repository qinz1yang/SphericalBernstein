import Cartan.Defs
import Cartan.Lib.ContactMeridianPullback
import Cartan.Lib.PhysicalMeridianEulerEquation

namespace Cartan.Spec

/-- At a regular spherical meridian the weighted area residual on any sphere-tangent velocity is minus the area times its signed normal component times the physical trace. -/
def regular_meridian_euler_projection : Prop :=
  ∀ (dim : ℕ) (surface : Cartan.Field (Cartan.Vec 4)) (site : ℝ × ℝ), Cartan.ContactMeridianPullback.RegularAt surface site → ∀ velocity : Cartan.Vec 4, inner ℝ velocity (surface site.1 site.2) = 0 → let field := Function.uncurry surface; let area := Cartan.PhysicalMeridianEulerEquation.meridianArea dim; Cartan.PlaneParametricEulerEquation.residual area field site velocity = -(area (Cartan.PlaneParametricEulerEquation.jet field site) * (inner ℝ velocity (Cartan.compactNormal surface site.1 site.2) * (Cartan.physicalGeometry dim surface site.1 site.2).trace))

end Cartan.Spec
