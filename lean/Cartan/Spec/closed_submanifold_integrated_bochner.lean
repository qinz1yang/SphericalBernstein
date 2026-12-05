import Cartan.Defs
import Cartan.Lib.PhysicalDistanceBochnerForms

namespace Cartan.Spec

/-- On a compact boundaryless C² Euclidean submanifold of even dimension 2 × half, an ambient C³ distance function with nonnegative Gauss remainder and the two pointwise Laplacian bounds gives the weak inequality for its squared gauge plus the squared trace constant. For scale L and drift b the losses are 2b² + 2Lb and b, and the inequality holds for every ambient C² test nonnegative on the submanifold. -/
def closed_submanifold_integrated_bochner : Prop :=
  ∀ (amb half : ℕ) (surface : Set (Cartan.Vec amb)) (distance energy : Cartan.Vec amb → ℝ) (scale trace drift : ℝ), 0 ≤ scale → 0 ≤ drift → Cartan.PhysicalChordGauge.ClosedCharts half surface → ContDiff ℝ 3 distance → Set.EqOn energy (Cartan.PhysicalDistanceBochnerForms.gaugeEnergy surface distance scale) surface → Cartan.PhysicalDistanceBochnerForms.LaplaceBounds surface distance scale trace drift → (∀ point ∈ surface, 0 ≤ Cartan.PhysicalDistanceBochnerForms.gaussRemainder surface distance scale point) → Cartan.PhysicalChordGauge.WeakBound half surface (fun point => energy point + trace ^ 2) (2 * drift ^ 2 + 2 * scale * drift) drift

end Cartan.Spec
