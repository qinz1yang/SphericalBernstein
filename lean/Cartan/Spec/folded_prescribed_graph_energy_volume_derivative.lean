import Cartan.Defs
import Cartan.Lib.FoldedSharpContinuation

namespace Cartan.Spec

/-- For every sufficiently finely prepared pair the derivative of the volume error in the height coordinate is at most the meridian mass factor divided by 65536 on the height gate. -/
def folded_prescribed_graph_energy_volume_derivative : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → Cartan.Folded.BufferedTube moving (Cartan.SharpContinuation.parameter dim) → Cartan.SharpContinuation.FineCenters moving dim (fun rows force => Cartan.SharpContinuation.SmallVolumeDerivative dim (Cartan.Folded.roundSection moving rows) force)

end Cartan.Spec
