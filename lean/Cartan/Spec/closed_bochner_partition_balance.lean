import Cartan.Defs
import Cartan.Lib.ClosedBochnerChart

namespace Cartan.Spec

/-- An exact balance for tests supported in a neighborhood of each surface point gives the exact balance for every ambient C² test by a finite partition of unity. -/
def closed_bochner_partition_balance : Prop :=
  ∀ (amb half : ℕ) (surface : Set (Cartan.Vec amb)) (distance : Cartan.Vec amb → ℝ) (scale trace : ℝ), Cartan.PhysicalChordGauge.ClosedCharts half surface → (∀ point ∈ surface, ∃ target : Set (Cartan.Vec amb), IsOpen target ∧ point ∈ target ∧ ∀ test : Cartan.Vec amb → ℝ, ContDiff ℝ 2 test → HasCompactSupport test → tsupport test ⊆ target → Cartan.ClosedBochnerChart.TestBalance half surface distance test scale trace) → ∀ test : Cartan.Vec amb → ℝ, ContDiff ℝ 2 test → Cartan.ClosedBochnerChart.TestBalance half surface distance test scale trace

end Cartan.Spec
