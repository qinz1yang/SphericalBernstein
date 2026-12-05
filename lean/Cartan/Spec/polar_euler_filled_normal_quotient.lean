import Cartan.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace Cartan.Spec

/-- If a continuously differentiable scalar flux vanishes locally on the first coordinate face, its quotient by that coordinate is jointly continuous when filled with the normal derivative on the face. -/
def polar_euler_filled_normal_quotient : Prop :=
  ∀ (flux : (ℝ × ℝ) → ℝ) (point : ℝ × ℝ), ContDiffAt ℝ 1 flux point → Filter.Eventually (fun base : ℝ × ℝ => base.1 = 0 → flux base = 0) (nhds point) → ContinuousAt (fun base : ℝ × ℝ => if base.1 = 0 then deriv (fun radial => flux (radial, base.2)) base.1 else flux base / base.1) point

end Cartan.Spec
