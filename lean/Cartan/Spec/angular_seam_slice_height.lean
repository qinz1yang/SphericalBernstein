import Cartan.Defs
import Cartan.Lib.SignedStripBarrierCalculus

namespace Cartan.Spec

/-- On one chamber slice, seam vanishing and a weighted angular derivative budget bound the absolute height up to the focal endpoint. The derivative bound on the last 2⁻⁴² of the chamber supplies the additive 2⁻⁴¹. -/
def angular_seam_slice_height : Prop :=
  ∀ (profile : ℝ × ℝ → ℝ) (time amplitude : ℝ), 0 ≤ amplitude → (∀ angle ∈ Cartan.AngularCylinder.angularChamber, ContDiffAt ℝ 1 profile (time, angle)) → profile (time, 0) = 0 → (∀ angle ∈ Cartan.AngularCylinder.angularChamber, |fderiv ℝ profile (time, angle) (0, 1)| ≤ 2) → Cartan.AngularCylinder.chamberSliceEnergy profile time ≤ amplitude ^ 2 → ∀ angle ∈ Cartan.AngularCylinder.angularChamber, |profile (time, angle)| ≤ 1 / 2 ^ 41 + 2 * amplitude

end Cartan.Spec
