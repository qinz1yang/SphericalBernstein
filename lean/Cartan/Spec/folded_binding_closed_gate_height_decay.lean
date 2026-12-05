import Cartan.Defs
import Cartan.Lib.FoldedBindingBarrierComparison

namespace Cartan.Spec

/-- A smooth closed-gate physical solution has height tending uniformly to zero at the binding. -/
def folded_binding_closed_gate_height_decay : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → Cartan.Folded.BufferedTube moving (Cartan.SharpContinuation.parameter dim) → Cartan.SharpContinuation.FineCenters moving dim (fun rows force => Cartan.SharpContinuation.OnClosedGate dim (Cartan.Folded.roundSection moving rows) force (fun height => ∀ eps : ℝ, 0 < eps → ∃ start : ℝ, ∀ logq label, start ≤ logq → label ∈ Set.Icc 0 (Real.pi / 6) → |height logq label| ≤ eps))

end Cartan.Spec
