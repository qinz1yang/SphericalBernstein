import Cartan.Defs
import Cartan.Lib.FoldedLiftChamberChords

namespace Cartan.Spec

/-- With signed axial entry as a local coordinate, the positive fixed-square slice speed gives a local upper bound on parameter distance by physical meridian chord length throughout the closed angular chamber at positive matrix radius. -/
def buffered_meridian_physical_chord : Prop :=
  ∀ (sectionMap : Cartan.Field (Cartan.Vec 4)) (param : ℝ), 0 < param → Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → (∀ site ∈ Cartan.FoldedLiftChords.chamber, ‖sectionMap site.1 site.2‖ = 1) → ∀ site ∈ Cartan.FoldedLiftChords.chamber, ContDiffAt ℝ 1 (Function.uncurry sectionMap) site → deriv (fun beta => sectionMap beta site.2 2) site.1 < 0 → Cartan.FoldedLiftChords.LowerChordWithinAt (Function.uncurry (Cartan.Folded.dilatedSection param sectionMap)) Cartan.FoldedLiftChords.chamber site

end Cartan.Spec
