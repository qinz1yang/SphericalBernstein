import Cartan.Defs
import Cartan.Lib.ClosedBochnerChart

namespace Cartan.Spec

/-- Integrating a pointwise lower bound for the source in the exact balance gives the weak bound with the same coefficients for any density agreeing with the gauge energy on the surface, after adding the squared trace to both densities. -/
def bochner_area_comparison : Prop :=
  ∀ (amb half : ℕ) (surface : Set (Cartan.Vec amb)) (distance energy : Cartan.Vec amb → ℝ) (scale trace loss gradientLoss : ℝ), Cartan.PhysicalChordGauge.ClosedCharts half surface → ContDiff ℝ 3 distance → Set.EqOn energy (Cartan.PhysicalDistanceBochnerForms.gaugeEnergy surface distance scale) surface → (∀ test : Cartan.Vec amb → ℝ, ContDiff ℝ 2 test → Cartan.ClosedBochnerChart.TestBalance half surface distance test scale trace) → (∀ test : Cartan.Vec amb → ℝ, ContDiff ℝ 2 test → (∀ point ∈ surface, 0 ≤ test point) → ∀ point ∈ surface, let density := Cartan.PhysicalDistanceBochnerForms.gaugeEnergy surface distance scale point + trace ^ 2; (-loss) * (density * test point) - gradientLoss * (density * ‖fderiv ℝ test point‖) ≤ Cartan.ClosedBochnerChart.surfaceSource surface distance test scale point) → Cartan.PhysicalChordGauge.WeakBound half surface (fun point => energy point + trace ^ 2) loss gradientLoss

end Cartan.Spec
