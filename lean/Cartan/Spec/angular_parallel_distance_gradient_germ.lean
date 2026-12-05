import Cartan.Defs
import Cartan.Lib.AngularParallelRayFrame

namespace Cartan.Spec

/-- At each admissible height, the cylinder gradient of inverse height along nearby labels equals the pair consisting of negative normal speed and the rotated angular normal. Principal coordinates and positive stretches at the chosen label suffice for this neighborhood identity. -/
def angular_parallel_distance_gradient_germ : Prop :=
  ∀ (dim : ℕ) (tube : Cartan.AngularCylinder.AngularTube dim) (base : Cartan.AngularCylinder.Point dim) (curvatures : Fin dim → ℝ), base ∈ tube.patch → tube.radius ≤ Real.pi / 2 → tube.principalCoordinates base curvatures → ∀ height : ℝ, |height| < tube.radius → (∀ index, 0 < 1 - curvatures index * Real.tan height) → Filter.EventuallyEq (nhds base) (fun label => Cartan.AngularCylinder.grad tube.distance (tube.ray label height)) (fun label => (-tube.normalSpeed label, tube.rayNormal label height))

end Cartan.Spec
