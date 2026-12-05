import Cartan.Defs
import Cartan.Lib.MovingAngularHessian

namespace Cartan.Spec

/-- The second derivative of weighted product-cylinder area for a moving angular normal graph equals the integral of the explicit quadratic density, including both mixed terms. In the invariant meridian coordinates with four angular curvatures it gives the signed second variation of Proposition 4. -/
def cartan_moving_angular_area_hessian : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (domain : Set (Cartan.Angular.Parameter n)) (position normal : Cartan.Angular.Family n) (weight : ℝ → ℝ) (height : Cartan.Angular.Parameter n → ℝ), IsOpen domain → Cartan.Angular.RegularFamily domain position normal → Continuous weight → ContDiff ℝ Cartan.Round.smoothOrder height → HasCompactSupport height → tsupport height ⊆ domain → HasDerivAt (deriv (Cartan.Angular.areaChange domain position normal weight height)) (MeasureTheory.integral (MeasureTheory.volume.restrict domain) (fun point => weight point.1 * Cartan.Angular.coefficient position normal height point)) 0

end Cartan.Spec
