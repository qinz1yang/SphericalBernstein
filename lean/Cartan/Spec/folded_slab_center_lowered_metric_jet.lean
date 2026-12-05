import Cartan.Defs
import Cartan.Lib.FoldedSlabCenterJet

namespace Cartan.Spec

/-- On the three meridian chart coordinates, differentiating the full tube metric at zero offset gives the inner product of a chart column with a second column, with the derivative of the time metric in the all-time entry. -/
def folded_slab_center_lowered_metric_jet : Prop :=
  ∀ (points : Cartan.Field (Cartan.Vec 3)) (param logq label : ℝ), 0 < param → ContDiffAt ℝ 2 (Function.uncurry points) (logq, label) → DifferentiableAt ℝ (Function.uncurry (Cartan.sliceNormal points)) (logq, label) → Cartan.FoldedSlabCenterJet.restrictedFirstKind (Cartan.tubeMetric points param) (Cartan.BindingCayleyColumns.center logq label 0) = Cartan.FoldedSlabCenterJet.meridianFirstKind points param logq label

end Cartan.Spec
