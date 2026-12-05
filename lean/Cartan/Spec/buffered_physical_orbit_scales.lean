import Cartan.Defs
import Cartan.Lib.FoldedLiftChamberChords

namespace Cartan.Spec

/-- At each meridian with positive source matrix radius a common positive factor bounds the physical axial radius and each physical ordered eigenvalue gap from below by the corresponding source quantity times that factor. -/
def buffered_physical_orbit_scales : Prop :=
  ∀ (sectionMap : Cartan.Field (Cartan.Vec 4)) (param : ℝ), 0 < param → Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ site ∈ Cartan.FoldedLiftChords.chamber, ‖sectionMap site.1 site.2‖ = 1 → Cartan.FoldedLiftChords.OrbitScaleAt (Cartan.Folded.dilatedSection param sectionMap) site

end Cartan.Spec
