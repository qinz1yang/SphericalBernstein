import Cartan.Defs
import Cartan.Lib.SignedRadialStrips

namespace Cartan.Spec

/-- For every parameter in the unit interval, the radial weight is continuous on the buffered strip. -/
def radial_buffer_weight_continuous : Prop :=
  ∀ (param : ℝ), param ∈ Set.Icc 0 1 → ContinuousOn (Cartan.AngularCylinder.radialWeight param) (Cartan.AngularCylinder.timeStrip param (1 / 3) 12)

end Cartan.Spec
