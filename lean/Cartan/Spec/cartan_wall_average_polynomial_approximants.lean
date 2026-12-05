import Cartan.Defs
import Cartan.Lib.CartanOrbitSection
import Cartan.Lib.EuclideanRapidPolynomialApproximation

namespace Cartan.Spec

/-- Averaging section polynomials over the twelve signed permutations preserves the degree and the uniform error bounds when the target has the wall symmetries. -/
def cartan_wall_average_polynomial_approximants : Prop :=
  ∀ (field : Cartan.Round.Space 4 → ℝ) (radius : ℝ) (polys : ℕ → MvPolynomial (Fin 4) ℝ), Cartan.Polar.WallSymmetries field → Cartan.PolyApprox.RapidOnBall radius field polys → ∃ averaged : ℕ → MvPolynomial (Fin 4) ℝ, Cartan.PolyApprox.RapidOnBall radius field averaged ∧ ∀ index, Cartan.Polar.WallSymmetries (Cartan.PolyApprox.eval (averaged index))

end Cartan.Spec
