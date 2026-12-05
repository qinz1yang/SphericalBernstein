import Cartan.Defs
import Cartan.Lib.MeridianProfileLocalization

namespace Cartan.Spec

/-- A common unweighted area factor for regular meridians also gives the finite Hausdorff mass over each nonempty open subrectangle. The same factor multiplies the Lebesgue integral of the density on that rectangle. -/
def rectangular_meridian_hausdorff_mass : Prop :=
  ∀ (k : ℕ) (factor : ℝ), 0 < factor → (∀ sectionMap : Cartan.Field (Cartan.Vec 4), Cartan.FoldedEndpointOrbits.RegularMeridian sectionMap → Set.PairwiseDisjoint Cartan.PhysicalChamberForms.chamber (fun site : ℝ × ℝ => Cartan.Folded.meridianOrbit k (sectionMap site.1 site.2)) → MeasureTheory.IntegrableOn (fun site : ℝ × ℝ => (Cartan.physicalGeometry k sectionMap site.1 site.2).density) Cartan.PhysicalChamberForms.chamber → (Cartan.area (Cartan.FoldedEndpointOrbits.positiveSamples k sectionMap)).toReal = factor * Cartan.chamberIntegral (fun beta label => (Cartan.physicalGeometry k sectionMap beta label).density)) → ∀ meridian : Cartan.Field (Cartan.Vec 4), Cartan.FoldedEndpointOrbits.RegularMeridian meridian → Set.PairwiseDisjoint Cartan.PhysicalChamberForms.chamber (fun site : ℝ × ℝ => Cartan.Folded.meridianOrbit k (meridian site.1 site.2)) → MeasureTheory.IntegrableOn (fun site : ℝ × ℝ => (Cartan.physicalGeometry k meridian site.1 site.2).density) Cartan.PhysicalChamberForms.chamber → Cartan.MeridianProfileLocalization.RectangleMass k meridian factor

end Cartan.Spec
