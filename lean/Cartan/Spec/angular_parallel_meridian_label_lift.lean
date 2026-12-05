import Cartan.Defs
import Cartan.Lib.AngularParallelRayFrame

namespace Cartan.Spec

/-- Correcting the time direction by the explicit tangential label shift lifts the parallel meridian with unit time component and angular component equal to normal speed times the rotated normal. -/
def angular_parallel_meridian_label_lift : Prop :=
  ∀ (dim : ℕ) (tube : Cartan.AngularCylinder.AngularTube dim) (base : Cartan.AngularCylinder.Point dim) (curvatures : Fin dim → ℝ), base ∈ tube.patch → tube.radius ≤ Real.pi / 2 → tube.principalCoordinates base curvatures → ∀ height : ℝ, |height| < tube.radius → (∀ index, 0 < 1 - curvatures index * Real.tan height) → fderiv ℝ (fun label => tube.ray label height) base (1, -(tube.rayLabelShift base curvatures height)) = tube.rayMeridian base height

end Cartan.Spec
