import Cartan.Defs
import Cartan.Lib.FoldedTestMeridian
import Cartan.Lib.FoldedCenterPreparation

namespace Cartan.Spec

/-- On interior labels the nonaxial ray is smooth at every angle. On the open buffered tube its image is open and the ray has a smooth inverse there. -/
def folded_buffered_ray_inverse_chart : Prop :=
  ∀ (moving : Cartan.MovingData) (param : ℝ), 0 < param → Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, (∀ band, ContDiff ℝ Cartan.Round.smoothOrder (rows band)) → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → let ray := Cartan.FoldedTestMeridian.ray param sectionMap; Set.InjOn ray Cartan.FoldedTestMeridian.closedTube → (∀ site : Cartan.FoldedTestMeridian.Site, site.1.2 ∈ Set.Ioo (-(Real.pi / 6)) (Real.pi / 6) → ContDiffAt ℝ Cartan.Round.smoothOrder ray site) ∧ IsOpen (Set.image ray Cartan.FoldedTestMeridian.openTube) ∧ ∃ read : Cartan.Vec 3 → Cartan.FoldedTestMeridian.Site, Set.LeftInvOn read ray Cartan.FoldedTestMeridian.openTube ∧ ContDiffOn ℝ Cartan.Round.smoothOrder read (Set.image ray Cartan.FoldedTestMeridian.openTube)

end Cartan.Spec
