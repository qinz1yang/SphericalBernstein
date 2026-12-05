import Cartan.Defs
import Cartan.Lib.OffBindingRayFeet

namespace Cartan.Spec

/-- For a ray continuous at nonzero matrix inputs, the normalized closed height band together with the binding is closed in the physical sphere. -/
def folded_off_binding_ray_band_closed : Prop :=
  ∀ (dim : ℕ) (ray : Cartan.FoldedDoubledRayAtlas.RayMap), ContinuousOn ray {site | site.2.1 ≠ 0} → IsClosed (Cartan.OffBindingRayFeet.band dim ray ∪ Cartan.FoldedGateSheetLimits.binding dim)

end Cartan.Spec
