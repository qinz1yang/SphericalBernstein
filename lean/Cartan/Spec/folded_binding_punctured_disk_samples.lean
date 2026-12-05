import Cartan.Defs
import Cartan.Lib.BindingDiskAngularInversion

namespace Cartan.Spec

/-- On each sufficiently small positive physical radius the orbits sampled by a root of the divided equation coincide with the entire scalar disk at that radius, including both focal walls. The collar limit depends only on the disk bounds and center geometry. -/
def folded_binding_punctured_disk_samples : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, (∀ band, ContDiff ℝ Cartan.Round.smoothOrder (rows band)) → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → Cartan.FoldedBindingCollar.PolarFrame param sectionMap → ∀ diskWidth > (0 : ℝ), ∀ bound > (0 : ℝ), ∃ limit > (0 : ℝ), limit ≤ diskWidth ∧ ∀ width > (0 : ℝ), width ≤ limit → ∀ (scalar : Cartan.Vec 5 → ℝ) (angle : Cartan.Field ℝ), Cartan.BindingDiskAngularInversion.DiskBounds diskWidth bound scalar → Cartan.BindingDiskAngularInversion.CollarRoot param sectionMap width (Cartan.BindingDiskAngularInversion.dividedEquation param sectionMap scalar) angle → Cartan.BindingDiskAngularInversion.AgreeOn dim (Set.Ioo 0 width) (Cartan.FoldedEndpointOrbitClosure.samples dim (Cartan.Folded.physicalAngularGraph param sectionMap angle)) (Cartan.BindingDiskAngularInversion.diskLocus dim scalar)

end Cartan.Spec
