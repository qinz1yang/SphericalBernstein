import Cartan.Defs
import Cartan.Lib.FoldedTestMeridian
import Cartan.Lib.FoldedCenterPreparation

namespace Cartan.Spec

/-- The nonaxial ray determines log radius, signed label and angle throughout the closed angular buffer. Its gaps are nonnegative there and strictly positive in the open tube, where its norm lies between zero and one. -/
def folded_buffered_ray_order_injection : Prop :=
  ∀ (moving : Cartan.MovingData) (param : ℝ), 0 < param → Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, (∀ band, ContDiff ℝ Cartan.Round.smoothOrder (rows band)) → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → let ray := Cartan.FoldedTestMeridian.ray param sectionMap; Set.InjOn ray Cartan.FoldedTestMeridian.closedTube ∧ Set.MapsTo ray Cartan.FoldedTestMeridian.openTube Cartan.FoldedTestMeridian.principalBand ∧ ∀ site ∈ Cartan.FoldedTestMeridian.closedTube, ∀ index, 0 ≤ Cartan.sliceGap (ray site) index

end Cartan.Spec
