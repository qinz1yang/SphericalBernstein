import Cartan.Defs
import Cartan.Lib.EquatorChamberEnergy
import Cartan.Spec.cartan_meridian_seam_weighted_poincare

namespace Cartan.Spec

/-- The given half-chamber gap of 18 makes the completed form nonnegative on every continuously differentiable profile vanishing on the seam. -/
def cartan_equator_meridian_integrated_gap : Prop :=
  Cartan.Spec.cartan_meridian_seam_weighted_poincare → ∀ (k : ℕ) (test : Cartan.Field ℝ), ContDiff ℝ 1 (Function.uncurry test) → (∀ beta : ℝ, test beta 0 = 0) → 0 ≤ Cartan.chamberIntegral (Cartan.EquatorChamber.squareDensity k test)

end Cartan.Spec
