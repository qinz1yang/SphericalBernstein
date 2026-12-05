import Cartan.Defs
import Cartan.Lib.FoldedGateImages

namespace Cartan.Spec

/-- At each closed-gate solution the linearized prescribed trace equation has trivial kernel on continuous signed chamber speeds with bounded center first jet. The conclusion is vanishing on the entire closed label interval. -/
def folded_gate_bounded_signed_jacobi : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → Cartan.Folded.CylinderBounds moving param → Cartan.SharpContinuation.FineCenters moving dim (fun rows force => let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.SharpContinuation.HessianBounds param sectionMap → Cartan.SharpContinuation.SmallVolumeDerivative dim sectionMap force → Cartan.FoldedGateImages.KernelOnGate dim sectionMap force)

end Cartan.Spec
