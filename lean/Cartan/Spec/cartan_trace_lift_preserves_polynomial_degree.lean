import Cartan.Defs
import Cartan.Lib.EuclideanRapidPolynomialApproximation
import Cartan.Lib.WallSpectralSection

namespace Cartan.Spec

/-- The pullback of a wall-invariant section polynomial along the spectral readout is an ambient polynomial of at most its original total degree. -/
def cartan_trace_lift_preserves_polynomial_degree : Prop :=
  ∀ (k : ℕ) (poly : MvPolynomial (Fin 4) ℝ), Cartan.Polar.WallSymmetries (Cartan.PolyApprox.eval poly) → ∃ lifted : MvPolynomial (Fin (k + 6)) ℝ, lifted.totalDegree ≤ poly.totalDegree ∧ ∀ point : Cartan.Round.Space (k + 6), Cartan.PolyApprox.eval lifted point = Cartan.PolyApprox.eval poly (Cartan.Polar.spectralSection k point)

end Cartan.Spec
