import Cartan.Defs
import Cartan.Lib.BindingSpeedEstimates

namespace Cartan.Spec

/-- On the binding half-cylinder the center slice and its angular normal have bounded first coordinate derivatives. The center dual norm is uniformly equivalent to the sum of the absolute coordinate derivatives. -/
def folded_binding_center_frame_control : Prop :=
  ∀ (moving : Cartan.MovingData) (param : ℝ), 0 < param → Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → Cartan.BindingSpeedEstimates.CenterControl param sectionMap

end Cartan.Spec
