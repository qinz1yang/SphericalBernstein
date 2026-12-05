import Cartan.Defs
import Cartan.Lib.FoldedSharpStripEstimates

namespace Cartan.Spec

/-- Comparison with signed multiples of the radial barrier controls the axial end from the slice at radius 3/8. Its minimum on this end is 7/16. -/
def folded_sharp_axial_barrier : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.compactForceBounds moving param → Cartan.Folded.BufferedTube moving param → Cartan.Folded.CylinderBounds moving param → Cartan.SharpContinuation.FineCenters moving dim (fun rows force => let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.SharpContinuation.SmallVolumeDerivative dim sectionMap force → Cartan.SharpContinuation.OnClosedGate dim sectionMap force (fun height => ∀ boundary : ℝ, 0 ≤ boundary → Cartan.FoldedSharpStripEstimates.HeightOn height {(3 / 8 : ℝ)} boundary → Cartan.FoldedSharpStripEstimates.HeightOn height (Set.Iic (3 / 8)) (max ((16 / 7) * boundary) (2 / 2 ^ 30))))

end Cartan.Spec
