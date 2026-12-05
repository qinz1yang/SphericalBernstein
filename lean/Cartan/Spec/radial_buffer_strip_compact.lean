import Cartan.Defs
import Cartan.Lib.SignedRadialStrips

namespace Cartan.Spec

/-- For every parameter in the unit interval, the buffered radial time strip is compact. -/
def radial_buffer_strip_compact : Prop :=
  ∀ (param : ℝ), param ∈ Set.Icc 0 1 → IsCompact (Cartan.AngularCylinder.timeStrip param (1 / 3) 12)

end Cartan.Spec
