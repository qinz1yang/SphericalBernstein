import Cartan.Defs
import Cartan.Lib.ClosedBochnerChart

namespace Cartan.Spec

/-- A chart balance gives the normalized surface-area balance, including integrability of both sides, for each ambient test compactly supported inside that chart target. -/
def bochner_chart_area_transport : Prop :=
  ∀ (amb half : ℕ) (surface : Set (Cartan.Vec amb)) (domain : Set (Cartan.Vec (2 * half))) (target : Set (Cartan.Vec amb)) (chart : Cartan.Vec (2 * half) → Cartan.Vec amb) (distance : Cartan.Vec amb → ℝ) (scale trace : ℝ), Cartan.PhysicalChordGauge.ClosedCharts half surface → Cartan.EuclidVar.Analysis.GeometricMeasure.Submanifold.IsLocalParametrization 2 surface domain target chart → ContDiff ℝ 3 distance → Cartan.ClosedBochnerChart.ChartBalance chart domain (distance ∘ chart) scale trace → ∀ (test : Cartan.Vec amb → ℝ), ContDiff ℝ 2 test → HasCompactSupport test → tsupport test ⊆ target → Cartan.ClosedBochnerChart.TestBalance half surface distance test scale trace

end Cartan.Spec
