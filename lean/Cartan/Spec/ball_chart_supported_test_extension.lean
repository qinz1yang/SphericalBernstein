import Cartan.Defs
import Cartan.Lib.PhysicalSlopeCharts

namespace Cartan.Spec

/-- A compactly supported twice continuously differentiable test in the three-ball has an ambient extension with the given trace on the four-ball and zero trace on the rest of the carrier. -/
def ball_chart_supported_test_extension : Prop :=
  ∀ (dim amb : ℕ) (carrier : Set (Cartan.Vec amb)) (chart : Cartan.PhysicalSlopeCharts.BallChart dim amb carrier) (test : Cartan.Vec dim → ℝ), ContDiff ℝ 2 test → HasCompactSupport test → tsupport test ⊆ Metric.ball (0 : Cartan.Vec dim) 3 → ∃ lift : Cartan.Vec amb → ℝ, ContDiff ℝ 2 lift ∧ Set.EqOn (lift ∘ chart.param) test (Metric.ball (0 : Cartan.Vec dim) 4) ∧ Set.EqOn lift 0 (carrier \ chart.region)

end Cartan.Spec
