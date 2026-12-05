import Cartan.Defs
import Cartan.Lib.SignedRadialStrips

namespace Cartan.Spec

/-- Throughout the buffered radial interval the continuous weight is at least 2⁻¹⁸ and the absolute drift is at most 22. The interval is compact and contains every closed core-centered time window of radius at most 1/128, including for parameter zero. -/
def radial_strip_buffer_weight_drift : Prop :=
  ∀ (param : ℝ), param ∈ Set.Icc 0 1 → IsCompact (Cartan.AngularCylinder.timeStrip param (1 / 3) 12) ∧ ContinuousOn (Cartan.AngularCylinder.radialWeight param) (Cartan.AngularCylinder.timeStrip param (1 / 3) 12) ∧ (∀ time ∈ Cartan.AngularCylinder.timeStrip param (1 / 3) 12, 1 / 2 ^ 18 ≤ Cartan.AngularCylinder.radialWeight param time ∧ |Cartan.AngularCylinder.radialDrift param time| ≤ 22) ∧ ∀ center ∈ Cartan.AngularCylinder.timeStrip param (3 / 8) 11, ∀ (width : ℝ), 0 < width → width ≤ 1 / 128 → Set.Icc (center - width) (center + width) ⊆ Cartan.AngularCylinder.timeStrip param (1 / 3) 12

end Cartan.Spec
