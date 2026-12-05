import Cartan.Defs
import Cartan.Lib.PhysicalChordGauge

namespace Cartan.Spec

/-- For continuous nonnegative energy on a compact embedded surface of positive even dimension and any real trace constant, the normalized chord Gaussian moment of energy plus squared trace converges to its density at each anchor. At positive scales the energy contribution is at most the Gaussian peak times total energy, and the moment against one is at most the peak times surface area. -/
def chord_gaussian_diagonal_mass : Prop :=
  ∀ (amb half : ℕ) (surface : Set (Cartan.Vec amb)) (energy : Cartan.Vec amb → ℝ) (trace : ℝ), 0 < half → Cartan.PhysicalChordGauge.ClosedCharts half surface → ContinuousOn energy surface → (∀ point ∈ surface, 0 ≤ energy point) → ∀ anchor ∈ surface, let measure := Cartan.PhysicalChordGauge.areaMeasure half surface; Cartan.PhysicalChordGauge.MomentBounds half (energy anchor) trace (MeasureTheory.integral measure energy) (measure.real Set.univ) (Cartan.PhysicalChordGauge.moment half surface (fun point => energy point + trace ^ 2) anchor) (Cartan.PhysicalChordGauge.moment half surface (fun _ => 1) anchor)

end Cartan.Spec
