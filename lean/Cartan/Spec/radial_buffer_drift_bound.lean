import Cartan.Defs
import Cartan.Lib.SignedRadialStrips

namespace Cartan.Spec

/-- The absolute radial drift is bounded by 22 throughout every admissible buffered strip. -/
def radial_buffer_drift_bound : Prop :=
  ∀ (param : ℝ), param ∈ Set.Icc 0 1 → ∀ (time : ℝ), time ∈ Cartan.AngularCylinder.timeStrip param (1 / 3) 12 → |Cartan.AngularCylinder.radialDrift param time| ≤ 22

end Cartan.Spec
