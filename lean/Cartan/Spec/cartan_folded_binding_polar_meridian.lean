import Cartan.Defs
import Cartan.Lib.FoldedBindingCollar
import Cartan.Lib.FoldedBufferedTube

namespace Cartan.Spec

/-- In physical radius and chamber label, extend the diagonal angular point and normal smoothly to the binding and its focal wall. Identify the selected meridian sample and show its source angle tends to zero uniformly. -/
def cartan_folded_binding_polar_meridian : Prop :=
  ∀ (data : Cartan.MovingData) (param : ℝ), 0 < param → Cartan.Folded.BufferedTube data param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows data param) rows → let sectionMap := Cartan.Folded.roundSection data rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → Nonempty (Cartan.FoldedBindingCollar.PolarFrame param sectionMap)

end Cartan.Spec
