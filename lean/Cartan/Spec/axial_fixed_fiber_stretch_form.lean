import Cartan.Defs
import Cartan.Lib.ReflectedAxialLift

namespace Cartan.Spec

/-- At a fixed unit fiber direction the numerator of the lift is a continuous linear map. Its inner product differs from the source inner product by the product of the two axial coordinates times the stretch coefficient. -/
def axial_fixed_fiber_stretch_form : Prop :=
  ∀ (dim : ℕ) (scale : ℝ), 0 < scale → ∀ direction : Cartan.Round.Space dim, ‖direction‖ = 1 → ∃ stretch : Cartan.Round.Space 7 →L[ℝ] Cartan.Round.Space (dim + 6), (∀ point : Cartan.Round.Space 7, Cartan.Axial.liftPoint scale point direction = (Cartan.Axial.dilationLength scale (Cartan.Round.axial point))⁻¹ • stretch point) ∧ ∀ left right : Cartan.Round.Space 7, inner ℝ (stretch left) (stretch right) = inner ℝ left right + (scale⁻¹ - 1) * Cartan.Round.axial left * Cartan.Round.axial right

end Cartan.Spec
