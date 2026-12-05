import Cartan.Defs
import Cartan.Lib.FoldedSpliceOrbit
import Cartan.Lib.RoundPatchCalculus

namespace Cartan.Spec

/-- Invert the squared axial coordinate smoothly in squared slope and matrix cubic, including zero slope and the two spectral walls. Identify the axial entry and nonaxial radius of the dilated center at every finite log-slope. -/
def cartan_folded_splice_square_profile : Prop :=
  ∀ (data : Cartan.MovingData) (param : ℝ), 0 < param → Cartan.Folded.BufferedTube data param → ∀ rows : Cartan.Folded.BandRows, (∀ band, ContDiff ℝ Cartan.Round.smoothOrder (rows band)) → let sectionMap := Cartan.Folded.roundSection data rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → Cartan.FoldedSpliceOrbit.RadialLaw param sectionMap

end Cartan.Spec
