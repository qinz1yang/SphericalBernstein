import Cartan.Defs
import Cartan.Lib.FoldedGateImages

namespace Cartan.Spec

/-- With trivial bounded signed angular kernel, smooth subsequence convergence and strict gate improvement, projection from physical solution images to time is a local homeomorphism relative to the unit interval. -/
def folded_gate_local_time_homeomorphism : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → Cartan.Folded.CylinderBounds moving param → Cartan.SharpContinuation.FineCenters moving dim (fun rows force => let sectionMap := Cartan.Folded.roundSection moving rows; let gate := Cartan.FoldedGateImages.imageGate dim sectionMap force; Cartan.FoldedGateImages.SmoothUpgrade dim gate → Cartan.FoldedGateImages.KernelOnGate dim sectionMap force → Cartan.SharpContinuation.OnClosedGate dim sectionMap force (Cartan.SharpContinuation.ImprovedJet param sectionMap) → IsLocalHomeomorph (fun point : gate => point.val.1))

end Cartan.Spec
