import Cartan.Defs
import Cartan.Lib.FoldedBindingScalarReadout

namespace Cartan.Spec

/-- Suppose the scalar field is continuously differentiable near zero and its value and derivative vanish there. Dividing its value at the rescaled angular vector by the physical radius gives a field differentiable at every unit angular vector for sufficiently large absolute cylinder time, with product gradient tending uniformly to zero on both ends. -/
def binding_divided_scalar_gradient : Prop :=
  ∀ field : Cartan.Vec 6 → ℝ, ContDiffAt ℝ 1 field 0 → field 0 = 0 → fderiv ℝ field 0 = 0 → ∀ error > (0 : ℝ), ∃ start : ℝ, ∀ point : Cartan.AngularCylinder.Point 6, ‖point.2‖ = 1 → start ≤ |point.1| → DifferentiableAt ℝ (Cartan.FoldedBindingScalarReadout.dividedScalar field) point ∧ Cartan.AngularCylinder.length (Cartan.AngularCylinder.grad (Cartan.FoldedBindingScalarReadout.dividedScalar field) point) ≤ error

end Cartan.Spec
