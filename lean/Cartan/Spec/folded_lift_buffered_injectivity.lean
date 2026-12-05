import Cartan.Defs
import Cartan.Lib.FoldedOrbitLift
import Cartan.Lib.FoldedBufferedTube
import Cartan.Lib.FoldedCenterPreparation

namespace Cartan.Spec

/-- Radial descent, zero-height slice injectivity and the ordered gap bounds recover the source from its physical image, also on the two end orbits and the walls. -/
def folded_lift_buffered_injectivity : Prop :=
  ∀ (data : Cartan.MovingData) (dim : ℕ) (param : ℝ), 0 < param → Cartan.Folded.BufferedTube data param → ∀ rows : Cartan.Folded.BandRows, let sectionMap := Cartan.Folded.roundSection data rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ lift : Cartan.Sphere (dim + 4) → Cartan.Sphere (dim + 5), Cartan.FoldedOrbitLift.IsMeridianLift (Cartan.Folded.dilatedSection param sectionMap) lift → Function.Injective lift

end Cartan.Spec
