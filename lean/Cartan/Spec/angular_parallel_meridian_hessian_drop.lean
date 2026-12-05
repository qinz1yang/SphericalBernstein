import Cartan.Defs
import Cartan.Lib.AngularParallelRayFrame

namespace Cartan.Spec

/-- Given the gradient and the meridian lift, the decrease of the Hessian on the unit meridian is the sum of the squared speed derivatives with their explicit stretch and speed factors. -/
def angular_parallel_meridian_hessian_drop : Prop :=
  ∀ (dim : ℕ) (tube : Cartan.AngularCylinder.AngularTube dim) (base : Cartan.AngularCylinder.Point dim) (curvatures : Fin dim → ℝ), base ∈ tube.patch → (∀ height : ℝ, |height| < tube.radius → Filter.EventuallyEq (nhds base) (fun label => Cartan.AngularCylinder.grad tube.distance (tube.ray label height)) (fun label => (-tube.normalSpeed label, tube.rayNormal label height))) → (∀ height : ℝ, |height| < tube.radius → fderiv ℝ (fun label => tube.ray label height) base (1, -(tube.rayLabelShift base curvatures height)) = tube.rayMeridian base height) → ∀ height : ℝ, |height| < tube.radius → tube.meridianHessianDiagonal base 0 - tube.meridianHessianDiagonal base height = Real.tan height * ∑ index : Fin dim, (Cartan.AngularCylinder.angularDiff tube.normalSpeed base (EuclideanSpace.single index 1) ^ 2 / (1 + tube.normalSpeed base ^ 2)) / (1 - curvatures index * Real.tan height)

end Cartan.Spec
