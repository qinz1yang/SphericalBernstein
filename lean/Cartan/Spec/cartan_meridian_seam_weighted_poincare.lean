import Cartan.Defs

namespace Cartan.Spec

/-- A continuously differentiable meridian test vanishing at the seam satisfies the weighted Poincaré inequality with constant 18 on the half chamber. -/
def cartan_meridian_seam_weighted_poincare : Prop :=
  ∀ test : ℝ → ℝ, ContDiff ℝ 1 test → test 0 = 0 → 0 ≤ ∫ angle in (0 : ℝ)..(Real.pi / 6), Real.cos (3 * angle) * ((deriv test angle) ^ 2 - 18 * (test angle) ^ 2)

end Cartan.Spec
