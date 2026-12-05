import Cartan.Defs
import Cartan.Lib.ClosedBochnerChart

namespace Cartan.Spec

/-- The two Laplacian bounds and the sign of the Gauss remainder bound the source pointwise from below by the reaction and derivative losses, with coefficients 2b² + 2Lb and b. -/
def bochner_reaction_flux_bound : Prop :=
  ∀ (amb : ℕ) (surface : Set (Cartan.Vec amb)) (distance test : Cartan.Vec amb → ℝ) (scale trace drift : ℝ), 0 ≤ scale → 0 ≤ drift → Cartan.PhysicalDistanceBochnerForms.LaplaceBounds surface distance scale trace drift → (∀ point ∈ surface, 0 ≤ Cartan.PhysicalDistanceBochnerForms.gaussRemainder surface distance scale point) → (∀ point ∈ surface, 0 ≤ test point) → ∀ point ∈ surface, let density := Cartan.PhysicalDistanceBochnerForms.gaugeEnergy surface distance scale point + trace ^ 2; (-(2 * drift ^ 2 + 2 * scale * drift)) * (density * test point) - drift * (density * ‖fderiv ℝ test point‖) ≤ Cartan.ClosedBochnerChart.surfaceSource surface distance test scale point

end Cartan.Spec
