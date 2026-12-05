import Cartan.Defs
import Cartan.Lib.FoldedDoubledRayCone

namespace Cartan.Spec

/-- At each compact square in [0,1), each point of the closed buffered meridian rectangle has an inverse chord bound against the whole rectangle. The bound may depend on the square and the point. -/
def folded_doubled_meridian_chord_recovery : Prop :=
  ∀ (moving : Cartan.MovingData) (param : ℝ), Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → Cartan.FoldedDoubledRayCone.MeridianChords sectionMap

end Cartan.Spec
