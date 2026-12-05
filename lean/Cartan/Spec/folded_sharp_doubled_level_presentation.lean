import Cartan.Defs
import Cartan.Lib.FoldedSharpLevelCoordinates

namespace Cartan.Spec

/-- Represent the closed-gate signed graph as the zero set of angular distance minus height on the doubled six-coordinate cylinder. The physical drift is admissible on the double. -/
def folded_sharp_doubled_level_presentation : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → Cartan.Folded.CylinderBounds moving param → Cartan.SharpContinuation.FineCenters moving dim (fun rows force => let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.SharpContinuation.OnClosedGate dim sectionMap force (fun height => ∃ graph : Cartan.AngularCylinder.LevelGraph 6, Cartan.FoldedSharpLevelCoordinates.Presentation param sectionMap height graph ∧ Cartan.AngularCylinder.admissibleDrift graph (Cartan.AngularCylinder.radialDrift param)))

end Cartan.Spec
