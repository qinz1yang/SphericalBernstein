import Cartan.Defs
import Cartan.Lib.FoldedChamberHessianFiber

namespace Cartan.Spec

/-- On the enlarged coefficient box, bound the Hessian change of the explicit fiber along the scaled segment by its length times the third-derivative row-sum budget. The estimate is uniform in the testing direction. -/
def folded_chamber_scaled_fiber_budget : Prop :=
  ∀ fiber : Cartan.FoldedChamberHessianFiber.Fiber, fiber.WithinBudget → ∀ height : ℝ, |height| ≤ 1 / 2 ^ 23 → ∀ slope : Cartan.Vec 2, ‖slope‖ ≤ 1 / 120000 → ∀ scale ∈ Set.Icc (0 : ℝ) 1, ∀ (value : ℝ) (direction : Cartan.Vec 2), |fiber.hessian (scale * height) (scale • slope) value direction - fiber.hessian 0 0 value direction| ≤ scale * (790 / 2 ^ 23 + 350 / 120000) * (value ^ 2 + ‖direction‖ ^ 2)

end Cartan.Spec
