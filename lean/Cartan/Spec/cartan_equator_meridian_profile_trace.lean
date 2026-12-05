import Cartan.Defs
import Cartan.Lib.EquatorChamberEnergy

namespace Cartan.Spec

/-- Restricting a signed equator speed to the full smooth diagonal section gives a jointly continuously differentiable physical speed profile that vanishes along the central seam. -/
def cartan_equator_meridian_profile_trace : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ speed : Cartan.Vec (k + 6) → ℝ, Cartan.Polar.SignedEquatorTest k speed → let test := Cartan.EquatorChamber.profile k speed; ContDiff ℝ 1 (Function.uncurry test) ∧ ∀ beta : ℝ, test beta 0 = 0

end Cartan.Spec
