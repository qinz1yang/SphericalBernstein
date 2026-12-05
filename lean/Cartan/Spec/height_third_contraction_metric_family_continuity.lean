import Cartan.Defs
import Cartan.Lib.FoldedCayleyMatrixScalarChart

namespace Cartan.Spec

/-- In fixed coordinates the contracted third derivative of height varies continuously with the parameter and the point of a jointly twice continuously differentiable metric family at a positive definite value. -/
def height_third_contraction_metric_family_continuity : Prop :=
  ∀ (Base : Type) [NormedAddCommGroup Base] [NormedSpace ℝ Base] (family : Base → Cartan.FoldedCayleyMatrixScalarChart.MetricField) (base : Base) (point : Cartan.Coords 6), Cartan.FoldedCayleyMatrixScalarChart.MetricC2At (Function.uncurry family) (base, point) → (family base point).PosDef → ContinuousAt (fun arg : Base × Cartan.Coords 6 => Cartan.FoldedSharpDistanceCharts.heightThirdSq (family arg.1) arg.2) (base, point)

end Cartan.Spec
