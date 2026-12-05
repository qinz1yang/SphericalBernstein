import Cartan.Defs
import Cartan.Lib.FoldedEndpointOrbits
import Cartan.Lib.PhysicalChamberOrbitSigns

namespace Cartan.Spec

/-- The explicit equatorial meridian is regular and has disjoint orbits at distinct chamber sites. Its density is integrable and its chamber integral is 2/105 in the first row and 8/945 in the second. -/
def round_meridian_chamber_calibration_data : Prop :=
  ∀ (k : ℕ), (k = 4 ∨ k = 6) → let meridian := Function.curry Cartan.PhysicalChamberOrbitChords.reference; Cartan.FoldedEndpointOrbits.RegularMeridian meridian ∧ Set.PairwiseDisjoint Cartan.PhysicalChamberForms.chamber (fun site : ℝ × ℝ => Cartan.Folded.meridianOrbit k (meridian site.1 site.2)) ∧ MeasureTheory.IntegrableOn (fun site : ℝ × ℝ => (Cartan.physicalGeometry k meridian site.1 site.2).density) Cartan.PhysicalChamberForms.chamber ∧ Cartan.chamberIntegral (fun beta label => (Cartan.physicalGeometry k meridian beta label).density) = (if k = 4 then 2 / 105 else 8 / 945)

end Cartan.Spec
