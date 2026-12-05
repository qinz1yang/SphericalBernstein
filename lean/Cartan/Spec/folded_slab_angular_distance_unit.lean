import Cartan.Defs
import Cartan.Lib.FoldedSlabRayCoordinates

namespace Cartan.Spec

/-- On the angular unit sphere, the angular gradient of the inverse offset coordinate has norm one. This identity holds also at the focal samples. -/
def folded_slab_angular_distance_unit : Prop :=
  ∀ (param : ℝ), 0 < param → ∀ (sectionMap : Cartan.Field (Cartan.Vec 4)) (chart : Cartan.FoldedSlabRayCoordinates.Chart param sectionMap), ∀ point ∈ chart.forward '' Cartan.FoldedSlabRayCoordinates.domain, ‖point.2‖ = 1 → ‖(Cartan.AngularCylinder.grad chart.distance point).2‖ = 1

end Cartan.Spec
