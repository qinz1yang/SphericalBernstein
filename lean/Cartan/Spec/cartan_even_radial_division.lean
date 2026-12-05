import Cartan.Defs
import Cartan.Lib.RoundPatchCalculus

namespace Cartan.Spec

/-- Assuming smoothness of parametric integrals over [0,1], the radial derivative of a smooth function f(r,z) that is even in r factors as r times a smooth function g(r,z) that is again even in r. -/
def cartan_even_radial_division : Prop :=
  (∀ (aux : ℕ) (integrand : ℝ → ℝ × Cartan.Round.Space aux → ℝ), ContDiff ℝ Cartan.Round.smoothOrder (fun point : ℝ × (ℝ × Cartan.Round.Space aux) => integrand point.1 point.2) → ContDiff ℝ Cartan.Round.smoothOrder (fun parameter : ℝ × Cartan.Round.Space aux => ∫ s in (0 : ℝ)..1, integrand s parameter)) → ∀ (aux : ℕ) (field : ℝ × Cartan.Round.Space aux → ℝ), ContDiff ℝ Cartan.Round.smoothOrder field → (∀ radius base, field (-radius, base) = field (radius, base)) → ∃ quotient : ℝ × Cartan.Round.Space aux → ℝ, ContDiff ℝ Cartan.Round.smoothOrder quotient ∧ (∀ radius base, quotient (-radius, base) = quotient (radius, base)) ∧ ∀ radius base, fderiv ℝ field (radius, base) (1, 0) = radius * quotient (radius, base)

end Cartan.Spec
