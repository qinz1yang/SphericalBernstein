import Cartan.Defs
import Cartan.Lib.SignedRadialStrips

namespace Cartan.Spec

/-- Every closed window of radius at most 1/128 around a core-strip center lies in the buffered strip. -/
def radial_core_window_containment : Prop :=
  ∀ (param : ℝ), param ∈ Set.Icc 0 1 → ∀ (center : ℝ), center ∈ Cartan.AngularCylinder.timeStrip param (3 / 8) 11 → ∀ (width : ℝ), 0 < width → width ≤ 1 / 128 → Set.Icc (center - width) (center + width) ⊆ Cartan.AngularCylinder.timeStrip param (1 / 3) 12

end Cartan.Spec
