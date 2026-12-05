import Cartan.Defs
import Cartan.Lib.FoldedCenterPreparation
import Cartan.Lib.FoldedBufferedTube

namespace Cartan.Spec

/-- Lift the smooth cap-preserving section with the supplied slice buffer to a smooth embedding of the standard sphere. Its range is exactly the dilated meridian orbit image. -/
def cartan_folded_buffered_orbit_embedding : Prop :=
  ∀ (data : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := 3 / ((dim : ℝ) - 1); Cartan.Folded.BufferedTube data param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows data param) rows → let sectionMap := Cartan.Folded.roundSection data rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → Cartan.FoldedCenterPreparation.SphereImage dim (Cartan.Folded.orbitImage dim (Cartan.Folded.dilatedSection param sectionMap))

end Cartan.Spec
