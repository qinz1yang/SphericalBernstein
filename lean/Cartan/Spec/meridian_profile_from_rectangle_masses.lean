import Cartan.Defs
import Cartan.Lib.MeridianProfileLocalization
import Cartan.Lib.PhysicalGraphChamberProfile

namespace Cartan.Spec

/-- If all rectangle masses of a separated regular meridian agree with the factor times its density measure, the positive-half integral of any bounded continuous weight with a common profile is given by that density times the profile. -/
def meridian_profile_from_rectangle_masses : Prop :=
  ∀ (k : ℕ) (factor : ℝ) (meridian : Cartan.Field (Cartan.Vec 4)), 0 < k → 0 < factor → Cartan.FoldedEndpointOrbits.RegularMeridian meridian → Set.PairwiseDisjoint Cartan.PhysicalChamberForms.chamber (fun site : ℝ × ℝ => Cartan.Folded.meridianOrbit k (meridian site.1 site.2)) → MeasureTheory.IntegrableOn (fun site : ℝ × ℝ => (Cartan.physicalGeometry k meridian site.1 site.2).density) Cartan.PhysicalChamberForms.chamber → Cartan.MeridianProfileLocalization.RectangleMass k meridian factor → ∀ (weight : Cartan.Vec (k + 6) → ℝ) (profile : Cartan.Field ℝ), let positive := Cartan.Round.inSpace (Cartan.FoldedEndpointOrbits.positiveSamples k meridian); ContinuousOn weight positive → (∃ bound : ℝ, ∀ point ∈ positive, ‖weight point‖ ≤ bound) → Cartan.PhysicalGraphChamberProfile.HasProfile k meridian weight profile → Cartan.MeridianProfileLocalization.halfIntegral k meridian weight = factor * Cartan.chamberIntegral (fun beta label => (Cartan.physicalGeometry k meridian beta label).density * profile beta label)

end Cartan.Spec
