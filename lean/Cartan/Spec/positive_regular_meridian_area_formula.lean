import Cartan.Defs
import Cartan.Lib.FoldedEndpointOrbits
import Cartan.Lib.PhysicalChamberForms

namespace Cartan.Spec

/-- For a regular meridian whose distinct open-chamber sites have disjoint orbits and whose density is integrable, the Hausdorff area of the positive samples is a fixed positive multiple of the chamber integral. The multiplier depends only on the dimension. -/
def positive_regular_meridian_area_formula : Prop :=
  ∀ k : ℕ, (k = 4 ∨ k = 6) → ∃ orbitFactor : ℝ, 0 < orbitFactor ∧ ∀ sectionMap : Cartan.Field (Cartan.Vec 4), Cartan.FoldedEndpointOrbits.RegularMeridian sectionMap → Set.PairwiseDisjoint Cartan.PhysicalChamberForms.chamber (fun site : ℝ × ℝ => Cartan.Folded.meridianOrbit k (sectionMap site.1 site.2)) → MeasureTheory.IntegrableOn (fun site : ℝ × ℝ => (Cartan.physicalGeometry k sectionMap site.1 site.2).density) Cartan.PhysicalChamberForms.chamber → (Cartan.area (Cartan.FoldedEndpointOrbits.positiveSamples k sectionMap)).toReal = orbitFactor * Cartan.chamberIntegral (fun beta label => (Cartan.physicalGeometry k sectionMap beta label).density)

end Cartan.Spec
