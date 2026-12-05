import Cartan.Defs
import Cartan.Lib.SignedStripBarrierCalculus

namespace Cartan.Spec

/-- For a continuously differentiable profile, the total weighted angular energy and the positive weight floor bound the minimum slice energy on each of the two closed half-windows. -/
def angular_energy_bracketing_slices : Prop :=
  ∀ (param divisor energy center width : ℝ) (profile : ℝ × ℝ → ℝ), 0 < divisor → 0 ≤ energy → 0 < width → IsCompact (Cartan.AngularCylinder.timeStrip param (1 / 3) 12) → ContinuousOn (Cartan.AngularCylinder.radialWeight param) (Cartan.AngularCylinder.timeStrip param (1 / 3) 12) → (∀ time ∈ Cartan.AngularCylinder.timeStrip param (1 / 3) 12, 1 / 2 ^ 18 ≤ Cartan.AngularCylinder.radialWeight param time) → Set.Icc (center - width) (center + width) ⊆ Cartan.AngularCylinder.timeStrip param (1 / 3) 12 → (∀ time ∈ Cartan.AngularCylinder.timeStrip param (1 / 3) 12, ∀ angle ∈ Cartan.AngularCylinder.angularChamber, ContDiffAt ℝ 1 profile (time, angle)) → Cartan.AngularCylinder.angularEnergy param divisor profile ≤ energy ^ 2 → ∃ left ∈ Set.Icc (center - width) center, ∃ right ∈ Set.Icc center (center + width), Cartan.AngularCylinder.chamberSliceEnergy profile left ≤ (2 ^ 18 * divisor / width) * energy ^ 2 ∧ Cartan.AngularCylinder.chamberSliceEnergy profile right ≤ (2 ^ 18 * divisor / width) * energy ^ 2

end Cartan.Spec
