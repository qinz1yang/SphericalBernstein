import Cartan.Defs
import Cartan.Lib.FoldedChamberHessianFiber

namespace Cartan.Spec

/-- Compute the second directional derivative at the zero fiber jet as a quadratic polynomial, including the speed and speed-gradient mixed terms. -/
def folded_chamber_zero_fiber_hessian : Prop :=
  ∀ (fiber : Cartan.FoldedChamberHessianFiber.Fiber) (value : ℝ) (direction : Cartan.Vec 2), let ratio := Real.sqrt (1 + fiber.speed ^ 2); let mean := -(∑ index : Fin 4, fiber.curv index); fiber.hessian 0 0 value direction = ‖direction‖ ^ 2 / ratio ^ 2 + 2 * mean * fiber.speed * value * direction 1 / ratio + 2 * fiber.speed * fiber.gradient * value * direction 0 / ratio ^ 2 + (mean ^ 2 - (∑ index : Fin 4, fiber.curv index ^ 2) - 4) * value ^ 2

end Cartan.Spec
