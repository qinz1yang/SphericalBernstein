import Cartan.Defs
import Cartan.Lib.PhysicalDistanceBochnerForms

namespace Cartan.Spec

/-- Take the trace of the distance Hessian on the tilted tangent plane and use the signed ray estimate to cancel the center trace. Bound both the absolute graph Laplacian and its product with the slope using the two row constants. -/
def physical_bochner_laplacian_bounds : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)) (height : Cartan.PhysicalDistanceHomotopy.Height k) (distance : Cartan.Vec (k + 6) → ℝ), (k = 4 ∨ k = 6) → Cartan.PhysicalSignedTube.SignedTube k center normal → Cartan.PhysicalDistanceHomotopy.Gate k center height (1 / 2000) → let surface := Cartan.PhysicalChordGauge.graphSet k center normal height; Cartan.PhysicalChordGauge.ClosedCharts (Cartan.PhysicalChordGauge.halfDim k) surface → Cartan.PhysicalDistanceBochnerForms.TubeCoordinate k center normal distance → Cartan.PhysicalDistanceBochnerForms.LeafBounds k center normal distance → Cartan.PhysicalDistanceBochnerForms.GraphTraceBounds k center normal height → (∀ point ∈ surface, Cartan.PhysicalDistanceBochnerForms.gaugeEnergy surface distance 160 point ≤ (1 / 2000 : ℝ) ^ 2) → Cartan.PhysicalDistanceBochnerForms.LaplaceBounds surface distance 160 (Cartan.PhysicalChordGauge.traceCap k) (Cartan.PhysicalChordGauge.drift k)

end Cartan.Spec
