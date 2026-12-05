import Cartan.Defs
import Cartan.Lib.EuclideanRapidPolynomialApproximation

namespace Cartan.Spec

/-- On a strictly smaller concentric ball, the norm of each polynomial derivative of order j is bounded by a constant times (degree+1)^(2j) times an outer-ball bound. -/
def cartan_polynomial_derivative_bound_on_balls : Prop :=
  ∀ (dim order : ℕ) (innerRadius outerRadius : ℝ), 0 < innerRadius → innerRadius < outerRadius → ∃ factor : ℝ, 0 ≤ factor ∧ ∀ (poly : MvPolynomial (Fin dim) ℝ) (bound : ℝ), 0 ≤ bound → (∀ point : Cartan.Round.Space dim, ‖point‖ ≤ outerRadius → |Cartan.PolyApprox.eval poly point| ≤ bound) → ∀ point : Cartan.Round.Space dim, ‖point‖ ≤ innerRadius → ‖iteratedFDeriv ℝ order (Cartan.PolyApprox.eval poly) point‖ ≤ factor * ((poly.totalDegree : ℝ) + 1) ^ (2 * order) * bound

end Cartan.Spec
