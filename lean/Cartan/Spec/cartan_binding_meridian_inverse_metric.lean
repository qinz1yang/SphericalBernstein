import Cartan.Defs
import Cartan.Lib.FoldedBindingCollar

namespace Cartan.Spec

/-- Uniformly bound the inverse tube metric on covectors in the time, label and height slots near the binding, up to regular points arbitrarily close to the focal wall. -/
def cartan_binding_meridian_inverse_metric : Prop :=
  ∀ (param : ℝ) (sectionMap : Cartan.Field (Cartan.Vec 4)), 0 < param → Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → Cartan.FoldedBindingCollar.PolarFrame param sectionMap → Cartan.FoldedBindingCollar.MeridianMetricBound param sectionMap

end Cartan.Spec
