import Cartan.Defs
import Cartan.Lib.CartanOrbitSection

namespace Cartan.Spec

/-- Given the even division identity and the derivative formula of radial lifts at every point, induction on the differentiability order shows that every radial lift f(|Z|,z) of a smooth function even in r is smooth, in every axial dimension. -/
def cartan_even_radial_lift_induction : Prop :=
  (∀ (aux : ℕ) (field : ℝ × Cartan.Round.Space aux → ℝ), ContDiff ℝ Cartan.Round.smoothOrder field → (∀ radius base, field (-radius, base) = field (radius, base)) → ∃ quotient : ℝ × Cartan.Round.Space aux → ℝ, ContDiff ℝ Cartan.Round.smoothOrder quotient ∧ (∀ radius base, quotient (-radius, base) = quotient (radius, base)) ∧ ∀ radius base, fderiv ℝ field (radius, base) (1, 0) = radius * quotient (radius, base)) → (∀ (dim aux : ℕ) (field quotient : ℝ × Cartan.Round.Space aux → ℝ), ContDiff ℝ Cartan.Round.smoothOrder field → ContDiff ℝ Cartan.Round.smoothOrder quotient → (∀ radius base, fderiv ℝ field (radius, base) (1, 0) = radius * quotient (radius, base)) → ∀ (axial : Cartan.Round.Space dim) (base : Cartan.Round.Space aux), HasFDerivAt (fun point : Cartan.Round.Space dim × Cartan.Round.Space aux => field (‖point.1‖, point.2)) (quotient (‖axial‖, base) • (innerSL ℝ axial).comp (ContinuousLinearMap.fst ℝ (Cartan.Round.Space dim) (Cartan.Round.Space aux)) + (fderiv ℝ field (‖axial‖, base)).comp ((ContinuousLinearMap.inr ℝ ℝ (Cartan.Round.Space aux)).comp (ContinuousLinearMap.snd ℝ (Cartan.Round.Space dim) (Cartan.Round.Space aux)))) (axial, base)) → ∀ dim : ℕ, Cartan.Polar.EvenRadialExtension dim

end Cartan.Spec
