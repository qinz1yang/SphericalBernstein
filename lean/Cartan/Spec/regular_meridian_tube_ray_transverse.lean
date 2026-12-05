import Cartan.Defs
import Cartan.Lib.FoldedMeridianRayIncidence

namespace Cartan.Spec

/-- If the regular principal orbits lie on a smooth short normal graph, their meridian cofactor pairs nontrivially with the round ray at each incident foot. -/
def regular_meridian_tube_ray_transverse : Prop :=
  ∀ (dim : ℕ), 2 ≤ dim → ∀ (meridian : Cartan.Field (Cartan.Vec 4)) (base : Set (Cartan.Sphere (dim + 5))) (normal : Cartan.Vec (dim + 6) → Cartan.Vec (dim + 6)) (offset : Cartan.Vec (dim + 6) → ℝ) (width : ℝ), Cartan.FoldedEndpointOrbits.RegularMeridian meridian → Cartan.Round.ClosedSurface (dim + 4) base → Cartan.Round.UnitNormal (dim + 4) (Cartan.Round.inSpace base) normal → Cartan.Round.TubeCoordinates base normal width → ContDiff ℝ Cartan.Round.smoothOrder offset → (∀ foot ∈ Cartan.Round.inSpace base, |offset foot| < width) → Cartan.FoldedEndpointOrbits.positiveSamples dim meridian ⊆ Cartan.Round.graph base normal offset → ∀ site ∈ Cartan.FoldedMeridianRayIncidence.incidence meridian base normal offset, Cartan.FoldedMeridianRayIncidence.pairing meridian normal offset site ≠ 0

end Cartan.Spec
