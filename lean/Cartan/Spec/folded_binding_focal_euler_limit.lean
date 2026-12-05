import Cartan.Defs
import Cartan.Lib.FoldedBindingContactGerms

namespace Cartan.Spec

/-- At an even focal contact, the signed trace difference has a one-sided limit from labels below the focal wall, and that limit is nonpositive. -/
def folded_binding_focal_euler_limit : Prop :=
  ∀ (points : Cartan.Field (Cartan.Vec 3)) (param : ℝ) (height : Cartan.Field ℝ) (sign amp logq : ℝ), let wall := Real.pi / 6; Cartan.FoldedBindingBarrierComparison.signedContact height sign amp logq wall → ContDiffAt ℝ 2 (Cartan.FoldedBindingContactGerms.reflectedHeight height) (logq, wall) → Cartan.FoldedBindingContactGerms.RegularAt points param logq wall (height logq wall) → Cartan.FoldedBindingContactGerms.NonnegativeSlopeHessianAt points param logq wall (height logq wall) → ∃ limit : ℝ, limit ≤ 0 ∧ Filter.Tendsto (Cartan.FoldedBindingContactGerms.signedTraceGap points param height sign amp logq) (nhdsWithin wall (Set.Iio wall)) (nhds limit)

end Cartan.Spec
