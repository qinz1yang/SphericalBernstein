import Cartan.Defs
import Cartan.Lib.FoldedBindingTrialFlux

namespace Cartan.Spec

/-- Beyond a single finite log radius the prepared and fitted binding trial trace increments agree exactly for every sufficiently fine center. -/
def folded_binding_tail_trace_agreement : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∃ roof : ℝ, Real.log 11 ≤ roof ∧ Cartan.SharpContinuation.FineCenters moving dim (fun rows _ => ∀ time label amp : ℝ, roof < time → label ∈ Set.Ioo 0 (Real.pi / 6) → |amp| ≤ 1 / 2 ^ 20 → Cartan.FoldedBindingTrialFlux.change (Cartan.Folded.sectionSlice (Cartan.Folded.roundSection moving rows)) param time label amp = Cartan.FoldedBindingTrialFlux.change (Cartan.angularSlice moving param) param time label amp)

end Cartan.Spec
