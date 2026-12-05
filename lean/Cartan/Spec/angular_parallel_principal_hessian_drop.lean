import Cartan.Defs
import Cartan.Lib.AngularParallelRayFrame

namespace Cartan.Spec

/-- Given the gradient along nearby labels, the decrease of the angular Hessian in each unit principal direction is tangent of the height times the corresponding curvature fraction. -/
def angular_parallel_principal_hessian_drop : Prop :=
  ∀ (dim : ℕ) (tube : Cartan.AngularCylinder.AngularTube dim) (base : Cartan.AngularCylinder.Point dim) (curvatures : Fin dim → ℝ), base ∈ tube.patch → tube.radius ≤ Real.pi / 2 → tube.principalCoordinates base curvatures → (∀ height : ℝ, |height| < tube.radius → ∀ index, 0 < 1 - curvatures index * Real.tan height) → (∀ height : ℝ, |height| < tube.radius → Filter.EventuallyEq (nhds base) (fun label => Cartan.AngularCylinder.grad tube.distance (tube.ray label height)) (fun label => (-tube.normalSpeed label, tube.rayNormal label height))) → ∀ height : ℝ, |height| < tube.radius → ∀ index : Fin dim, tube.sliceHessianDiagonal base 0 index - tube.sliceHessianDiagonal base height index = Real.tan height * ((1 + curvatures index ^ 2) / (1 - curvatures index * Real.tan height))

end Cartan.Spec
