import Cartan.Defs
import Cartan.Lib.RoundHausdorffVariation
import Cartan.Spec.round_patch_hausdorff_area_formula

namespace Cartan.Spec

/-- The integrated Gram ratio has first derivative minus the trace paired with speed. At a center with zero trace, its second derivative is minus the Jacobi pairing by the Gram determinant expansion and integration by parts. -/
def round_integrated_jacobian_first_and_second_variations : Prop :=
  Cartan.Spec.round_patch_hausdorff_area_formula → ∀ (k : ℕ) (surface : Set (Cartan.Sphere (k + 5))), Cartan.Round.ClosedSurface (k + 4) surface → ∀ normal speed, Cartan.Round.UnitNormal (k + 4) (Cartan.Round.inSpace surface) normal → Cartan.Round.SmoothAlong (k + 4) (Cartan.Round.inSpace surface) speed → HasDerivAt (Cartan.Round.integratedNormalJacobian surface normal speed) (Cartan.Round.firstVariation surface normal speed) 0 ∧ (Cartan.Round.Minimal (k + 4) (Cartan.Round.inSpace surface) → HasDerivAt (deriv (Cartan.Round.integratedNormalJacobian surface normal speed)) (Cartan.Round.jacobiVariation surface normal speed) 0)

end Cartan.Spec
