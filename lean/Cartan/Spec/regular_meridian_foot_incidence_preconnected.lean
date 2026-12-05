import Cartan.Defs
import Cartan.Lib.FoldedMeridianRayIncidence

namespace Cartan.Spec

/-- In a round normal tube, the principal meridian sites with their unit axes and physical feet form a preconnected set when all principal orbit samples lie on the short graph. -/
def regular_meridian_foot_incidence_preconnected : Prop :=
  ∀ (dim : ℕ), 2 ≤ dim → ∀ (meridian : Cartan.Field (Cartan.Vec 4)) (base : Set (Cartan.Sphere (dim + 5))) (normal : Cartan.Vec (dim + 6) → Cartan.Vec (dim + 6)) (offset : Cartan.Vec (dim + 6) → ℝ) (width : ℝ), Cartan.FoldedEndpointOrbits.RegularMeridian meridian → Cartan.Round.TubeCoordinates base normal width → (∀ foot ∈ Cartan.Round.inSpace base, |offset foot| < width) → Cartan.FoldedEndpointOrbits.positiveSamples dim meridian ⊆ Cartan.Round.graph base normal offset → IsPreconnected (Cartan.FoldedMeridianRayIncidence.incidence meridian base normal offset)

end Cartan.Spec
