import Cartan.Defs
import Cartan.Lib.EquatorNormalVariation

namespace Cartan.Spec

/-- The half-chamber Poincaré inequality implies nonnegativity of the physical equator Jacobi form on every smooth signed test compactly supported in the regular band. -/
def cartan_equator_jacobi_from_meridian_poincare : Prop :=
  (∀ test : ℝ → ℝ, ContDiff ℝ 1 test → test 0 = 0 → 0 ≤ ∫ angle in (0 : ℝ)..(Real.pi / 6), Real.cos (3 * angle) * ((deriv test angle) ^ 2 - 18 * (test angle) ^ 2)) → ∀ (k : ℕ), 2 ≤ k → ∀ speed : Cartan.Vec (k + 6) → ℝ, Cartan.Polar.SignedEquatorTest k speed → 0 ≤ Cartan.Round.jacobiVariation (Cartan.Polar.equator k) (Cartan.Polar.equatorUnitNormal k) speed

end Cartan.Spec
