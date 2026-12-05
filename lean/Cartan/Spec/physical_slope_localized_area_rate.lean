import Cartan.Defs
import Cartan.Lib.PhysicalSlopeAreaTesting

namespace Cartan.Spec

/-- The difference of the two geometric area variations in a lifted local test equals the coordinate flux and source pairing times the Euclidean Hausdorff normalization. -/
def physical_slope_localized_area_rate : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)), Cartan.PhysicalSignedTube.SignedTube k center normal → ∀ chart : Cartan.PhysicalSlopeCharts.BallChart (k + 4) (k + 6) (Cartan.PhysicalSlopeCharts.Carrier k center), Cartan.PhysicalSlopeCharts.RegularRay chart.param (normal ∘ chart.param) → ContDiffOn ℝ 2 (Cartan.PhysicalSlopeCharts.density chart.param (normal ∘ chart.param)) (Cartan.PhysicalSlopeAreaTesting.jetStrip (k + 4)) → ∀ (time : ℝ) (height : Cartan.PhysicalDistanceHomotopy.Height k), ContDiff ℝ 2 height → (∀ point ∈ Cartan.PhysicalSlopeCharts.Carrier k center, |height point| < 1 / 1024) → ∀ (test : Cartan.Vec (k + 4) → ℝ) (lift : Cartan.PhysicalDistanceHomotopy.Height k), ContDiff ℝ 2 test → HasCompactSupport test → tsupport test ⊆ Metric.ball (0 : Cartan.Vec (k + 4)) 3 → ContDiff ℝ 2 lift → Set.EqOn (lift ∘ chart.param) test (Metric.ball (0 : Cartan.Vec (k + 4)) 4) → Set.EqOn lift 0 (Cartan.PhysicalSlopeCharts.Carrier k center \ chart.region) → Cartan.PhysicalSlopeAreaTesting.areaRate k center normal height lift - (1 - time) * Cartan.PhysicalSlopeAreaTesting.areaRate k center normal 0 lift = (Cartan.PatchHausdorffArea.normalization (k + 4) : ℝ) * Cartan.PhysicalSlopeAreaTesting.chartPairing chart.param (normal ∘ chart.param) time (height ∘ chart.param) test

end Cartan.Spec
