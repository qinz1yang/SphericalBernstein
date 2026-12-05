import Cartan.Defs
import Cartan.Lib.FoldedPhysicalParallelCoordinates

namespace Cartan.Spec

/-- For log radius at most zero, the physical time derivative of the signed compact axial coordinate has absolute value at most the square root of one plus the parameter. -/
def folded_axial_compact_clock_rate : Prop :=
  ∀ param : ℝ, 0 < param → ∀ time : ℝ, time ≤ 0 → |Cartan.timeRate param time * deriv Cartan.FoldedPhysicalParallelCoordinates.timeAxis time| ≤ Real.sqrt (1 + param)

end Cartan.Spec
