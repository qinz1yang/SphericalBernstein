import Cartan.Defs
import Cartan.Lib.LevelCylinderGeometry

namespace Cartan.Spec

/-- The derivative of the cylinder location along affine time, angle, and fiber curves is the displayed blockwise product-rule expression. -/
def cylinder_band_affine_derivative : Prop :=
  ∀ (dim : ℕ) (time : ℝ) (angle : Cartan.Round.Space 6) (direction : Cartan.Round.Space dim) (rate : ℝ) (angular : Cartan.Round.Space 6) (fiber : Cartan.Round.Space dim), HasDerivAt (fun step : ℝ => Cartan.Cylinder.location (time + step * rate) (angle + step • angular) (direction + step • fiber)) (Cartan.Round.join ((rate / Real.cosh time ^ 2) • direction + Real.tanh time • fiber) ((-((Real.cosh time)⁻¹ * Real.tanh time * rate)) • angle + (Real.cosh time)⁻¹ • angular)) 0

end Cartan.Spec
