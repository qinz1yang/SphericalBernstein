import Cartan.Defs
import Cartan.Lib.PhysicalDistanceHomotopy

namespace Cartan.Spec

/-- For each ambient twice continuously differentiable height the displaced section density is integrable over the open chamber, including up to all four edges. -/
def physical_displaced_density_integrable_on_chamber : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)), (k = 4 ∨ k = 6) → Cartan.PhysicalSignedTube.SignedTube k center normal → Cartan.PhysicalChamberForms.ChamberBounds k center → ∀ height : Cartan.PhysicalDistanceHomotopy.Height k, ContDiff ℝ 2 height → MeasureTheory.IntegrableOn (fun site : ℝ × ℝ => (Cartan.physicalGeometry k (Cartan.PhysicalDistanceHomotopy.displacedSection k center height) site.1 site.2).density) Cartan.PhysicalChamberForms.chamber

end Cartan.Spec
