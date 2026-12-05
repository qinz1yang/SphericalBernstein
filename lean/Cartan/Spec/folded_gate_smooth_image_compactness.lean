import Cartan.Defs
import Cartan.Lib.FoldedGateImages

namespace Cartan.Spec

/-- The pairs of times and physical solution images in the closed gate form a compact set. Every convergent sequence in it has a subsequence of normal graphs over its limit whose offsets tend to zero at every derivative order. -/
def folded_gate_smooth_image_compactness : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → Cartan.Folded.CylinderBounds moving param → Cartan.SharpContinuation.FineCenters moving dim (fun rows force => let gate := Cartan.FoldedGateImages.imageGate dim (Cartan.Folded.roundSection moving rows) force; IsCompact gate ∧ Cartan.FoldedGateImages.SmoothUpgrade dim gate)

end Cartan.Spec
