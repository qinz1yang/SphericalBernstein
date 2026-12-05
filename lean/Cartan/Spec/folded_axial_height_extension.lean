import Cartan.Defs
import Cartan.Lib.FoldedAxialBarrierContact

namespace Cartan.Spec

/-- Every closed-gate height extends continuously in the physical radius coordinate to the compact positive half-collar, including the entire face at radius zero. -/
def folded_axial_height_extension : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → Cartan.Folded.CylinderBounds moving param → Cartan.SharpContinuation.FineCenters moving dim (fun rows force => Cartan.SharpContinuation.OnClosedGate dim (Cartan.Folded.roundSection moving rows) force (fun height => ∃ value : ℝ × ℝ → ℝ, Cartan.FoldedAxialBarrierContact.ExtendsHeight height value))

end Cartan.Spec
