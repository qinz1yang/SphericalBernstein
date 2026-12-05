import Cartan.Defs
import Cartan.Lib.FoldedCoreSlabModel

namespace Cartan.Spec

/-- On the radial buffer a closed-gate solution has a smooth cylinder level presentation in the signed angular tube. Its distance and defining functions agree with the folded normal coordinates on rays, and all buffered carrier points are represented by rotated closed-label graph samples. -/
def folded_core_slab_level_presentation : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → Cartan.Folded.CylinderBounds moving param → Cartan.SharpContinuation.FineCenters moving dim (fun rows force => let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.SharpContinuation.OnClosedGate dim sectionMap force (fun height => ∃ graph : Cartan.AngularCylinder.LevelGraph 6, Cartan.FoldedCoreSlab.Presents param sectionMap height graph))

end Cartan.Spec
