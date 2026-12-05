import Cartan.Defs
import Cartan.Lib.RoundPatchCalculus

namespace Cartan.Spec

/-- If the radial derivative of a smooth f(r,z) equals r g(r,z), then away from the axis Z = 0 the radial lift F(Z,z) = f(|Z|,z) has derivative (h,w) ↦ g(|Z|,z)⟪Z,h⟫ + Df(|Z|,z)(0,w). -/
def cartan_radial_lift_derivative_off_axis : Prop :=
  ∀ (dim aux : ℕ) (field quotient : ℝ × Cartan.Round.Space aux → ℝ), ContDiff ℝ Cartan.Round.smoothOrder field → (∀ radius base, fderiv ℝ field (radius, base) (1, 0) = radius * quotient (radius, base)) → ∀ (axial : Cartan.Round.Space dim) (base : Cartan.Round.Space aux), axial ≠ 0 → HasFDerivAt (fun point : Cartan.Round.Space dim × Cartan.Round.Space aux => field (‖point.1‖, point.2)) (quotient (‖axial‖, base) • (innerSL ℝ axial).comp (ContinuousLinearMap.fst ℝ (Cartan.Round.Space dim) (Cartan.Round.Space aux)) + (fderiv ℝ field (‖axial‖, base)).comp ((ContinuousLinearMap.inr ℝ ℝ (Cartan.Round.Space aux)).comp (ContinuousLinearMap.snd ℝ (Cartan.Round.Space dim) (Cartan.Round.Space aux)))) (axial, base)

end Cartan.Spec
