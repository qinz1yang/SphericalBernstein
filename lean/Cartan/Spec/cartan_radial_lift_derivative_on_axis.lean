import Cartan.Defs
import Cartan.Lib.RoundPatchCalculus

namespace Cartan.Spec

/-- If the radial derivative of a smooth f(r,z) equals r g(r,z) with g continuous, then on the axis Z = 0 the radial lift F(Z,z) = f(|Z|,z) is differentiable with derivative (h,w) ↦ Df(0,z)(0,w). -/
def cartan_radial_lift_derivative_on_axis : Prop :=
  ∀ (dim aux : ℕ) (field quotient : ℝ × Cartan.Round.Space aux → ℝ), ContDiff ℝ Cartan.Round.smoothOrder field → Continuous quotient → (∀ radius base, fderiv ℝ field (radius, base) (1, 0) = radius * quotient (radius, base)) → ∀ base : Cartan.Round.Space aux, HasFDerivAt (fun point : Cartan.Round.Space dim × Cartan.Round.Space aux => field (‖point.1‖, point.2)) ((fderiv ℝ field (0, base)).comp ((ContinuousLinearMap.inr ℝ ℝ (Cartan.Round.Space aux)).comp (ContinuousLinearMap.snd ℝ (Cartan.Round.Space dim) (Cartan.Round.Space aux)))) (0, base)

end Cartan.Spec
