import Cartan.Defs
import Cartan.Lib.AxialFocalWeightedEuler

namespace Cartan.Spec

/-- Taking the two coordinate derivatives of a scalar field loses one order of finite differentiability at a point. -/
def polar_euler_slope_regularity : Prop :=
  ∀ (degree : ℕ) (field : (ℝ × ℝ) → ℝ) (point : ℝ × ℝ), ContDiffAt ℝ (degree + 1) field point → ContDiffAt ℝ degree (Cartan.AxialFocalWeightedEuler.slope field) point

end Cartan.Spec
