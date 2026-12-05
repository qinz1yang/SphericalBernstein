import Cartan.Defs
import Mathlib.Analysis.Real.Sqrt

namespace Cartan.Spec

/-- Absorb the loss in the contact quadratic and transfer the resulting positive-root bound to every slope dominated by the peak energy. -/
def slope_energy_quadratic_absorption : Prop :=
  ∀ (candidate peak value height scale curvature traceGrad traceSize forcing gradientCost loss : ℝ), 0 ≤ peak → |value| ≤ height → 0 < scale → 0 ≤ curvature → 0 ≤ traceGrad → 0 ≤ traceSize → 0 ≤ forcing → 0 ≤ gradientCost → 2 * loss ≤ scale ^ 2 → candidate ^ 2 ≤ peak ^ 2 + scale ^ 2 * value ^ 2 → (scale ^ 2 - loss) * peak ^ 2 - ((traceGrad + 8 * curvature * scale ^ 2) * |value| + gradientCost) * peak - scale ^ 2 * (traceSize * value ^ 2 + forcing * |value|) ≤ 0 → candidate ≤ (scale + 16 * curvature + 2 * traceGrad / scale ^ 2) * height + 2 * gradientCost / scale ^ 2 + Real.sqrt (2 * traceSize * height ^ 2 + 2 * forcing * height)

end Cartan.Spec
