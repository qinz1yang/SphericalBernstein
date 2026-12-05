import Cartan.Defs
import Cartan.Lib.BindingDiskAngularInversion

namespace Cartan.Spec

/-- Simultaneous reflection of the label and angle negates the divided equation whenever the disk scalar is odd and invariant under oriented matrix conjugation on its ball. -/
def binding_divided_signed_ray_law : Prop :=
  ∀ (moving : Cartan.MovingData) (param : ℝ), 0 < param → Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, (∀ band, ContDiff ℝ Cartan.Round.smoothOrder (rows band)) → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ diskWidth > (0 : ℝ), ∀ scalar : Cartan.Vec 5 → ℝ, (∀ (rotation : Cartan.FoldedBindingMatrix.Rotation) (matrix : Cartan.Vec 5), matrix ∈ Metric.ball 0 diskWidth → scalar (Cartan.FoldedBindingMatrix.action rotation matrix) = scalar matrix) → (∀ matrix ∈ Metric.ball (0 : Cartan.Vec 5) diskWidth, scalar (-matrix) = -scalar matrix) → ∀ site ∈ Cartan.BindingDiskAngularInversion.sites param diskWidth Cartan.SharpContinuation.labels, ∀ amp : ℝ, let equation := Cartan.BindingDiskAngularInversion.dividedEquation param sectionMap scalar; equation ((site.1, -site.2), -amp) = -equation (site, amp)

end Cartan.Spec
