import Cartan.Defs
import Cartan.Lib.PhysicalDistanceBochnerForms

namespace Cartan.Spec

/-- Use the Gauss equation and the Hessian of the restricted tube distance to absorb the shape terms in the squared Hessian and 160² times the squared slope. -/
def physical_bochner_gauss_absorption : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)) (height : Cartan.PhysicalDistanceHomotopy.Height k) (distance : Cartan.Vec (k + 6) → ℝ), (k = 4 ∨ k = 6) → Cartan.PhysicalSignedTube.SignedTube k center normal → Cartan.PhysicalDistanceHomotopy.Gate k center height (1 / 2000) → let surface := Cartan.PhysicalChordGauge.graphSet k center normal height; Cartan.PhysicalChordGauge.ClosedCharts (Cartan.PhysicalChordGauge.halfDim k) surface → Cartan.PhysicalDistanceBochnerForms.TubeCoordinate k center normal distance → Cartan.PhysicalDistanceBochnerForms.LeafBounds k center normal distance → Cartan.PhysicalDistanceBochnerForms.GraphTraceBounds k center normal height → (∀ point ∈ surface, Cartan.PhysicalDistanceBochnerForms.gaugeEnergy surface distance 160 point ≤ (1 / 2000 : ℝ) ^ 2) → ∀ point ∈ surface, 0 ≤ Cartan.PhysicalDistanceBochnerForms.gaussRemainder surface distance 160 point

end Cartan.Spec
