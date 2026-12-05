import Cartan.Defs
import Cartan.Lib.FoldedSharpContinuation

namespace Cartan.Spec

/-- The short radial strip comparison and the two end barriers improve the height on a prescribed solution with small energy. The sharp intrinsic gradient estimate then improves its center slope, with uniform margins at both gates. -/
def folded_sharp_graph_height_and_slope : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.compactForceBounds moving param → Cartan.Folded.BufferedTube moving param → Cartan.Folded.CylinderBounds moving param → Cartan.SharpContinuation.FineCenters moving dim (fun rows force => let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.SharpContinuation.SmallVolumeDerivative dim sectionMap force → Cartan.SharpContinuation.OnClosedGate dim sectionMap force (fun height => Cartan.SharpContinuation.energySq param sectionMap height ≤ (94 / 10 ^ 15) ^ 2 → Cartan.SharpContinuation.ImprovedJet param sectionMap height))

end Cartan.Spec
