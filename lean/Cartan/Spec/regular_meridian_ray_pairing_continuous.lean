import Cartan.Defs
import Cartan.Lib.FoldedMeridianRayIncidence

namespace Cartan.Spec

/-- For a regular meridian and a smooth base unit normal, the cofactor and round ray have a continuous pairing on incident sites and feet. -/
def regular_meridian_ray_pairing_continuous : Prop :=
  ∀ (dim : ℕ) (meridian : Cartan.Field (Cartan.Vec 4)) (base : Set (Cartan.Sphere (dim + 5))) (normal : Cartan.Vec (dim + 6) → Cartan.Vec (dim + 6)) (offset : Cartan.Vec (dim + 6) → ℝ), Cartan.FoldedEndpointOrbits.RegularMeridian meridian → Cartan.Round.ClosedSurface (dim + 4) base → Cartan.Round.UnitNormal (dim + 4) (Cartan.Round.inSpace base) normal → Continuous offset → ContinuousOn (Cartan.FoldedMeridianRayIncidence.pairing meridian normal offset) (Cartan.FoldedMeridianRayIncidence.incidence meridian base normal offset)

end Cartan.Spec
