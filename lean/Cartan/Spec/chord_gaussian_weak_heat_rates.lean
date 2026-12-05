import Cartan.Defs
import Cartan.Lib.PhysicalChordGauge

namespace Cartan.Spec

/-- On a compact embedded surface of positive even dimension with bounded squared Euclidean mean curvature, take a continuous nonnegative weight satisfying the weak Laplacian estimate with nonnegative loss and nonnegative drift. The weighted chord Gaussian moment and the moment against one satisfy their respective lower differential inequalities at every positive time. -/
def chord_gaussian_weak_heat_rates : Prop :=
  ∀ (amb half : ℕ) (surface : Set (Cartan.Vec amb)) (density : Cartan.Vec amb → ℝ) (curvature loss drift : ℝ), 0 < half → Cartan.PhysicalChordGauge.ClosedCharts half surface → Cartan.PhysicalChordGauge.CurvatureBound surface curvature → ContinuousOn density surface → (∀ point ∈ surface, 0 ≤ density point) → 0 ≤ loss → 0 ≤ drift → Cartan.PhysicalChordGauge.WeakBound half surface density loss drift → ∀ anchor ∈ surface, Cartan.PhysicalChordGauge.LowerRate (Cartan.PhysicalChordGauge.moment half surface density anchor) (curvature / 4 + loss) (drift * Real.sqrt half) ∧ Cartan.PhysicalChordGauge.LowerRate (Cartan.PhysicalChordGauge.moment half surface (fun _ => 1) anchor) (curvature / 4) 0

end Cartan.Spec
