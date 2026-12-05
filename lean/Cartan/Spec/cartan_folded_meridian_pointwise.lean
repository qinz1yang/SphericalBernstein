import Cartan.Defs

namespace Cartan.Spec

/-- The zero-height sheet and speed checks bound the meridian length from below and above and give the Jacobian lower bound. They also give the four intrinsic slice estimates with their strict shape, speed and speed-gradient bounds. -/
def cartan_folded_meridian_pointwise : Prop :=
  ∀ (moving : Cartan.MovingData) (param logq label : ℝ), let points := Cartan.angularSlice moving param; Cartan.sheetBounds points param logq label 0 → Cartan.speedConversion moving param ![logq,label,0,0,0,0] → let measure := Cartan.measureSlice points param; let slice := measure logq label; let speed := Real.sqrt (1 + slice.speed ^ 2); (1 / 12 ≤ slice.length ∧ slice.length ≤ 8 ∧ 1 / 4096 ≤ slice.jac) ∧ ((∑ index, slice.curv index ^ 2) < 25 ∧ speed < 13 / 10 ∧ |deriv (fun angle => (measure logq angle).speed) label / slice.length| < 2 ∧ slice.length ^ 2 ≤ 10 * slice.jac * speed)

end Cartan.Spec
