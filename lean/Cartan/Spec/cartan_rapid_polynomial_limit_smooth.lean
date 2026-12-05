import Cartan.Defs
import Cartan.Lib.EuclideanRapidPolynomialApproximation
import Cartan.Spec.cartan_polynomial_derivative_bound_on_balls

namespace Cartan.Spec

/-- Given the interior polynomial derivative bounds, rapid uniform polynomial approximation on every ball implies smoothness on the entire Euclidean space. -/
def cartan_rapid_polynomial_limit_smooth : Prop :=
  Cartan.Spec.cartan_polynomial_derivative_bound_on_balls → ∀ (dim : ℕ) (field : Cartan.Round.Space dim → ℝ), (∀ radius : ℝ, 0 < radius → ∃ polys : ℕ → MvPolynomial (Fin dim) ℝ, Cartan.PolyApprox.RapidOnBall radius field polys) → ContDiff ℝ Cartan.Round.smoothOrder field

end Cartan.Spec
