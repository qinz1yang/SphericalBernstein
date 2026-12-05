import Cartan.Defs
import Cartan.Lib.FoldedSharpContinuation

namespace Cartan.Spec

/-- With a signed Hessian gap, a small prescribed volume derivative, and uniform gate improvement, the compact physical graph equation has a continuous branch of embedded signed graphs from its actual zero-height center through time one. -/
def folded_closed_gate_prescribed_branch : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → Cartan.Folded.CylinderBounds moving param → Cartan.SharpContinuation.FineCenters moving dim (fun rows force => let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.SharpContinuation.HessianBounds param sectionMap → Cartan.SharpContinuation.SmallVolumeDerivative dim sectionMap force → Cartan.SharpContinuation.OnClosedGate dim sectionMap force (Cartan.SharpContinuation.ImprovedJet param sectionMap) → ∃ family heights, Cartan.SharpContinuation.IsBranch dim sectionMap force family heights)

end Cartan.Spec
