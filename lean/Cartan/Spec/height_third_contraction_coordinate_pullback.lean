import Cartan.Defs
import Cartan.Lib.FoldedCayleyMatrixScalarChart

namespace Cartan.Spec

/-- A locally invertible change of coordinates preserving coordinate two preserves the full third height contraction of a positive definite metric when the source metric agrees with the pullback as a germ. -/
def height_third_contraction_coordinate_pullback : Prop :=
  ∀ (source target : Cartan.FoldedCayleyMatrixScalarChart.MetricField) (chart : Cartan.Coords 6 → Cartan.Coords 6) (coord : Cartan.Coords 6), ContDiffAt ℝ 3 chart coord → (fderiv ℝ chart coord).IsInvertible → (∀ᶠ point in nhds coord, chart point 2 = point 2) → Cartan.FoldedCayleyMatrixScalarChart.MetricC2At target (chart coord) → (∀ᶠ point in nhds (chart coord), (target point).PosDef) → (source =ᶠ[nhds coord] Cartan.FoldedCayleyMatrixScalarChart.pullMetric target chart) → Cartan.FoldedSharpDistanceCharts.heightThirdSq source coord = Cartan.FoldedSharpDistanceCharts.heightThirdSq target (chart coord)

end Cartan.Spec
