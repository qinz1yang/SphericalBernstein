import Cartan.Defs
import Cartan.Lib.FoldedSlabDistanceFrame

namespace Cartan.Spec

/-- Suppose the actual fiber satisfies WithinBudget (curvature norm at most 5001/1000, speed factor at most 1301/1000, and absolute speed gradient at most 2001/1000) and the fitted time-meridian block has quadratic bound 12. If the time entry, meridional speed gradient, and meridional curvature each differ from their fitted values by at most 1/1000, every offset of absolute value at most 2^(-23) has parallel quadratic bound 1201/100 on the time and four angular components. -/
def folded_slab_parallel_form_perturbation : Prop :=
  ∀ (actual : Cartan.FoldedChamberHessianFiber.Fiber) (acceleration fittedAcceleration fittedGradient fittedCurvature offset : ℝ), actual.WithinBudget → Cartan.FoldedSlabDistanceFrame.centerBlockBound fittedAcceleration fittedGradient fittedCurvature 12 → |acceleration - fittedAcceleration| ≤ 1 / 1000 → |actual.gradient - fittedGradient| ≤ 1 / 1000 → |actual.curv 0 - fittedCurvature| ≤ 1 / 1000 → |offset| ≤ 1 / 2 ^ 23 → Cartan.FoldedSlabDistanceFrame.parallelFormBound actual acceleration offset (1201 / 100)

end Cartan.Spec
