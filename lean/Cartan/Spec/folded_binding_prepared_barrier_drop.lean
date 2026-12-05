import Cartan.Defs
import Cartan.Lib.FoldedBindingBarrierComparison

namespace Cartan.Spec

/-- Transfer the finite-amplitude binding barrier drop from the original rows to sufficiently fine prepared rows, losing at most one quarter of the drop. -/
def folded_binding_prepared_barrier_drop : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → Cartan.Folded.BufferedTube moving (Cartan.SharpContinuation.parameter dim) → Cartan.Folded.CylinderBounds moving (Cartan.SharpContinuation.parameter dim) → Cartan.SharpContinuation.FineCenters moving dim (fun rows _ => ∀ logq label amp : ℝ, 11 ≤ Real.exp logq → label ∈ Set.Ioo 0 (Real.pi / 6) → |amp| ≤ 1 / 2 ^ 20 → amp * Cartan.FoldedBindingBarrierComparison.increment dim (Cartan.Folded.roundSection moving rows) (fun _ angle => amp * Cartan.FoldedBindingBarrierComparison.shape angle) logq label ≤ -(3 / 4) * amp ^ 2)

end Cartan.Spec
