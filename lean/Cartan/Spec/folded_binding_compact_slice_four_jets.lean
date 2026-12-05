import Cartan.Defs
import Cartan.Lib.FoldedBindingTrialFlux

namespace Cartan.Spec

/-- On every finite closed binding strip the prepared logarithmic slice converges to the fitted slice through four joint space derivatives, including at both angular endpoints. -/
def folded_binding_compact_slice_four_jets : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ roof : ℝ, Real.log 11 ≤ roof → ∀ tolerance : ℝ, 0 < tolerance → Cartan.SharpContinuation.FineCenters moving dim (fun rows _ => Cartan.FoldedBindingTrialFlux.FourJetsClose (Cartan.angularSlice moving param) (Cartan.Folded.sectionSlice (Cartan.Folded.roundSection moving rows)) roof tolerance)

end Cartan.Spec
