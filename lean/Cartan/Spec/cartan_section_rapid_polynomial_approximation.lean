import Cartan.Defs
import Cartan.Lib.EuclideanRapidPolynomialApproximation

namespace Cartan.Spec

/-- On each closed ball, a smooth section function admits polynomials of degree at most n with uniform error of order (n+1) to every negative integer power. -/
def cartan_section_rapid_polynomial_approximation : Prop :=
  ∀ (field : Cartan.Round.Space 4 → ℝ), ContDiff ℝ Cartan.Round.smoothOrder field → ∀ radius : ℝ, 0 < radius → ∃ polys : ℕ → MvPolynomial (Fin 4) ℝ, Cartan.PolyApprox.RapidOnBall radius field polys

end Cartan.Spec
