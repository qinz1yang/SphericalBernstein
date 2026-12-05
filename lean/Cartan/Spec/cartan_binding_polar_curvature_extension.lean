import Cartan.Defs
import Cartan.Lib.FoldedBindingCollar

namespace Cartan.Spec

/-- Extend the four regular-chamber angular curvatures smoothly in radius and label over a smaller closed strip, including the vanishing-gap wall. -/
def cartan_binding_polar_curvature_extension : Prop :=
  ∀ (param : ℝ) (sectionMap : Cartan.Field (Cartan.Vec 4)), 0 < param → Cartan.FoldedBindingCollar.PolarFrame param sectionMap → Cartan.FoldedBindingCollar.CurvatureExtension param sectionMap

end Cartan.Spec
