import Cartan.Defs
import Cartan.Lib.RoundHausdorffVariation
import Cartan.Spec.round_patch_hausdorff_area_formula

namespace Cartan.Spec

/-- Near time zero the Hausdorff area of the spherical normal graph equals the integral over the initial surface of the deformed-to-initial Gram area ratio. -/
def round_normal_area_eq_integrated_jacobian_near_zero : Prop :=
  Cartan.Spec.round_patch_hausdorff_area_formula → ∀ (k : ℕ) (surface : Set (Cartan.Sphere (k + 5))), Cartan.Round.ClosedSurface (k + 4) surface → ∀ normal speed, Cartan.Round.UnitNormal (k + 4) (Cartan.Round.inSpace surface) normal → Cartan.Round.SmoothAlong (k + 4) (Cartan.Round.inSpace surface) speed → Filter.EventuallyEq (nhds (0 : ℝ)) (Cartan.Round.normalArea surface normal speed) (Cartan.Round.integratedNormalJacobian surface normal speed)

end Cartan.Spec
