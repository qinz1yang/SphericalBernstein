import Cartan.Defs
import Cartan.Lib.AxialTraceCharts

namespace Cartan.Spec

/-- The metric of the normalized lift with direction held fixed is the source Gram matrix with a rank-one height correction, divided by the squared dilation length. -/
def axial_meridian_gram_formula : Prop :=
  ∀ (dim : ℕ) (scale : ℝ), 0 < scale → scale ≤ 1 → ∀ (surface : Set (Cartan.Sphere 6)) (point : Cartan.Round.Space 7) (source : Cartan.Round.Patch 5 7), source.At (Cartan.Round.inSpace surface) point → ∀ direction : Cartan.Round.Space dim, ‖direction‖ = 1 → let meridian := Cartan.AxialTraceCharts.meridianPatch scale source direction; Cartan.Round.metric meridian.chart meridian.base = Cartan.AxialTraceCharts.meridianMetric scale source

end Cartan.Spec
