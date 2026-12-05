import Cartan.Defs
import Cartan.Lib.FoldedBindingBarrierComparison

namespace Cartan.Spec

/-- At a signed contact away from the interface and seam, ellipticity orders the signed contact traces. At the focal wall it gives the order to arbitrarily small error at nearby regular labels of the same radius. -/
def folded_binding_signed_contact_order : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → Cartan.Folded.BufferedTube moving (Cartan.SharpContinuation.parameter dim) → Cartan.SharpContinuation.FineCenters moving dim (fun rows force => let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.SharpContinuation.OnClosedGate dim sectionMap force (fun height => ∀ sign amp logq label : ℝ, Cartan.FoldedBindingBarrierComparison.signedContact height sign amp logq label → amp ≤ 1 / 2 ^ 20 → ∀ eps : ℝ, 0 < eps → ∃ angle ∈ Set.Ioo 0 (Real.pi / 6), |angle - label| < eps ∧ sign * (Cartan.FoldedBindingBarrierComparison.increment dim sectionMap height logq angle - Cartan.FoldedBindingBarrierComparison.increment dim sectionMap (fun _ z => (sign * amp) * Cartan.FoldedBindingBarrierComparison.shape z) logq angle) ≤ eps))

end Cartan.Spec
