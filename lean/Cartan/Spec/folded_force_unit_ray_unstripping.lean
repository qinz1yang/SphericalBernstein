import Cartan.Defs
import Cartan.Spec.folded_force_inverse_gram_cofactors

namespace Cartan.Spec

/-- Restoring the odd factor in the stripped certificate gives the signed sum of the stretched cone meridian contraction and the compact orbit terms. -/
def folded_force_unit_ray_unstripping : Prop :=
  Cartan.Spec.folded_force_inverse_gram_cofactors → ∀ (moving : Cartan.MovingData) (param beta label : ℝ), 0 < param → Cartan.interior beta label → let points := Cartan.compactPoint moving param; ContDiffAt ℝ 2 (Function.uncurry points) (beta, label) → Cartan.compactNormal points beta label ≠ 0 → points beta label 2 ≠ 0 → (∀ index : Fin 3, Cartan.gap (points beta label).ofLp index ≠ 0) → let radial := Real.sin beta ^ 2; let angular := Real.sin (3 * label) ^ 2; Real.sqrt (radial * angular) * Cartan.strippedTrace moving param radial angular = Cartan.SlabForceCone.meridian param points beta label + Cartan.SlabForceCone.orbit points beta label

end Cartan.Spec
