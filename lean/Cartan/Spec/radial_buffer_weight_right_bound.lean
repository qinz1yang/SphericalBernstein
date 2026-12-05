import Cartan.Defs
import Cartan.Lib.SignedRadialStrips

namespace Cartan.Spec

/-- On the portion of the buffered strip whose radial coordinate is at least sqrt(3/5), the radial weight is at least 2⁻¹⁸. -/
def radial_buffer_weight_right_bound : Prop :=
  ∀ (param : ℝ), param ∈ Set.Icc 0 1 → ∀ (time : ℝ), time ∈ Cartan.AngularCylinder.timeStrip param (1 / 3) 12 → Real.sqrt (3 / 5) ≤ Cartan.AngularCylinder.radialVariable param time → 1 / 2 ^ 18 ≤ Cartan.AngularCylinder.radialWeight param time

end Cartan.Spec
