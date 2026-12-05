import Cartan.Defs
import Cartan.Lib.FoldedSharpStripEstimates

namespace Cartan.Spec

/-- Comparison with signed multiples of the positive angular barrier controls the binding end from the slice at radius 11. Its maximum on the positive half-chamber is five. -/
def folded_sharp_binding_barrier : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.compactForceBounds moving param → Cartan.Folded.BufferedTube moving param → Cartan.Folded.CylinderBounds moving param → Cartan.SharpContinuation.FineCenters moving dim (fun rows force => let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.SharpContinuation.SmallVolumeDerivative dim sectionMap force → Cartan.SharpContinuation.OnClosedGate dim sectionMap force (fun height => ∀ boundary : ℝ, 0 ≤ boundary → Cartan.FoldedSharpStripEstimates.HeightOn height {(11 : ℝ)} boundary → Cartan.FoldedSharpStripEstimates.HeightOn height (Set.Ici 11) (5 * max boundary (2 / 2 ^ 30))))

end Cartan.Spec
