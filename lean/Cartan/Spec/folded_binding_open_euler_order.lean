import Cartan.Defs
import Cartan.Lib.FoldedBindingContactGerms

namespace Cartan.Spec

/-- At an open-chamber contact, matching first jets and a nonnegative slope Hessian give exact signed Euler trace order. -/
def folded_binding_open_euler_order : Prop :=
  ∀ (points : Cartan.Field (Cartan.Vec 3)) (param : ℝ) (height : Cartan.Field ℝ) (sign amp logq label : ℝ), Cartan.FoldedBindingBarrierComparison.signedContact height sign amp logq label → label < Real.pi / 6 → ContDiffAt ℝ 2 (Function.uncurry height) (logq, label) → Cartan.FoldedBindingContactGerms.RegularAt points param logq label (height logq label) → Cartan.FoldedBindingContactGerms.NonnegativeSlopeHessianAt points param logq label (height logq label) → Cartan.FoldedBindingContactGerms.signedTraceGap points param height sign amp logq label ≤ 0

end Cartan.Spec
