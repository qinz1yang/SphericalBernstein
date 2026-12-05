import Cartan.Defs
import Cartan.Lib.FoldedSharpLevelCoordinates

namespace Cartan.Spec

/-- The absolute angular distance and intrinsic slope tend uniformly to zero on the graph as cylinder time tends to either infinity. -/
def folded_sharp_level_binding_decay : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → Cartan.Folded.CylinderBounds moving param → Cartan.SharpContinuation.FineCenters moving dim (fun rows force => let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.SharpContinuation.OnClosedGate dim sectionMap force (fun height => ∀ graph : Cartan.AngularCylinder.LevelGraph 6, Cartan.FoldedSharpLevelCoordinates.Presentation param sectionMap height graph → Cartan.AngularCylinder.bindingDecay graph))

end Cartan.Spec
