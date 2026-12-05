import Cartan.Defs
import Cartan.Lib.BindingDiskAngularInversion

namespace Cartan.Spec

/-- The divided equation of a smooth disk is jointly smooth at each finite site of radius less than the disk width, including the seam and closed walls, at every angle. -/
def binding_divided_closed_site_smooth : Prop :=
  ∀ (moving : Cartan.MovingData) (param : ℝ), 0 < param → Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, (∀ band, ContDiff ℝ Cartan.Round.smoothOrder (rows band)) → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ diskWidth > (0 : ℝ), ∀ scalar : Cartan.Vec 5 → ℝ, ContDiffOn ℝ Cartan.Round.smoothOrder scalar (Metric.ball 0 diskWidth) → ∀ site ∈ Cartan.BindingDiskAngularInversion.sites param diskWidth Cartan.SharpContinuation.labels, ∀ amp : ℝ, ContDiffAt ℝ Cartan.Round.smoothOrder (Cartan.BindingDiskAngularInversion.dividedEquation param sectionMap scalar) (site, amp)

end Cartan.Spec
