import Cartan.Defs
import Cartan.Spec.cylinder_band_affine_derivative

namespace Cartan.Spec

/-- Assuming the affine derivative formula, the fixed-fiber lift scales the Gram matrix of a smooth quotient chart with tangent angular columns by the squared hyperbolic secant. -/
def cylinder_band_fixed_fiber_gram : Prop :=
  Cartan.Spec.cylinder_band_affine_derivative → ∀ (dim : ℕ) (chart : Cartan.Round.Space 5 → Cartan.Round.Space 7) (base : Cartan.Round.Space 5) (direction : Cartan.Round.Space dim), ContDiffAt ℝ Cartan.Round.smoothOrder chart base → 0 < Cartan.Round.axial (chart base) → ‖direction‖ = 1 → ‖Cartan.Round.horizontal (chart base)‖ = 1 → (∀ index, @inner ℝ _ _ (Cartan.Round.horizontal (Cartan.Round.first chart base index)) (Cartan.Round.horizontal (chart base)) = 0) → Cartan.Round.metric (fun coord => Cartan.Cylinder.location (Cartan.Round.axial (chart coord)) (Cartan.Round.horizontal (chart coord)) direction) base = ((Real.cosh (Cartan.Round.axial (chart base)))⁻¹ ^ 2) • Cartan.Round.metric chart base

end Cartan.Spec
