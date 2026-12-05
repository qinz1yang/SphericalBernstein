import Cartan.Defs
import Cartan.Spec.cylinder_band_affine_derivative

namespace Cartan.Spec

/-- Assuming the affine derivative formula, its norm on tangent angular and fiber velocities gives the round metric. -/
def cylinder_band_differential_norm : Prop :=
  Cartan.Spec.cylinder_band_affine_derivative → ∀ (dim : ℕ), 2 ≤ dim → ∀ (time : ℝ) (angle : Cartan.Round.Space 6) (direction : Cartan.Round.Space dim), 0 < time → ‖angle‖ = 1 → ‖direction‖ = 1 → ∀ (rate : ℝ) (angular : Cartan.Round.Space 6) (fiber : Cartan.Round.Space dim), @inner ℝ _ _ angular angle = 0 → @inner ℝ _ _ fiber direction = 0 → ‖deriv (fun step : ℝ => Cartan.Cylinder.location (time + step * rate) (angle + step • angular) (direction + step • fiber)) 0‖ ^ 2 = (rate ^ 2 + ‖angular‖ ^ 2 + Real.sinh time ^ 2 * ‖fiber‖ ^ 2) / Real.cosh time ^ 2

end Cartan.Spec
