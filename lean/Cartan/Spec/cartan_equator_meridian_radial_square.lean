import Cartan.Defs
import Cartan.Lib.EquatorChamberEnergy

namespace Cartan.Spec

/-- Integration by parts in the physical polar angle completes the radial derivative to a square and leaves angular potential four. The endpoint flux vanishes for every continuously differentiable profile. -/
def cartan_equator_meridian_radial_square : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ test : Cartan.Field ℝ, ContDiff ℝ 1 (Function.uncurry test) → Cartan.chamberIntegral (Cartan.EquatorChamber.physicalDensity k test) = Cartan.chamberIntegral (Cartan.EquatorChamber.squareDensity k test)

end Cartan.Spec
