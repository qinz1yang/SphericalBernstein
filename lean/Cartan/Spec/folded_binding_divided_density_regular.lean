import Cartan.Defs
import Cartan.Lib.FoldedBindingContactGerms

namespace Cartan.Spec

/-- After division by the distance to the positive focal wall, the area integrand is twice continuously differentiable in position, height and slopes. The divided center mass is continuous and positive, including at the wall. -/
def folded_binding_divided_density_regular : Prop :=
  ∀ (moving : Cartan.MovingData) (param : ℝ) (rows : Cartan.Folded.BandRows), 0 < param → Cartan.Folded.BufferedTube moving param → Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → Cartan.FoldedCenterPreparation.SectionBuffer (Cartan.Folded.roundSection moving rows) → ∀ logq label value : ℝ, label ∈ Set.Ioc 0 (Real.pi / 6) → |value| < 1 / 2 ^ 18 → Cartan.FoldedBindingContactGerms.RegularAt (Cartan.Folded.sectionSlice (Cartan.Folded.roundSection moving rows)) param logq label value

end Cartan.Spec
