import Cartan.Defs
import Cartan.Lib.FoldedSlabCenterJet

namespace Cartan.Spec

/-- At zero offset the explicit time and unit-meridian lift has its Euclidean squared length in the tube metric. The certified lower bound on the inverse offset entry makes the metric invertible and identifies its inverse offset row. -/
def folded_slab_center_metric_lift : Prop :=
  ∀ (points : Cartan.Field (Cartan.Vec 3)) (param logq label : ℝ), 0 < param → Cartan.FoldedContactGram.Frame points param logq label → let coord := Cartan.BindingCayleyColumns.center logq label 0; let metric := Cartan.tubeMetric points param coord; 1 ≤ metric⁻¹ 2 2 → metric⁻¹ 2 = Cartan.FoldedSlabCenterJet.offsetRow points param logq label ∧ ∀ time meridian : ℝ, Cartan.quadratic metric (Cartan.FoldedSlabCenterJet.lift points param logq label time meridian) = time ^ 2 + meridian ^ 2

end Cartan.Spec
