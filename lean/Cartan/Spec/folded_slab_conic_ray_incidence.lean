import Cartan.Defs
import Cartan.Lib.FoldedSlabHeightIncidence

namespace Cartan.Spec

/-- The chart value at a represented height has positive time and nonzero angular part. Inserting every unit axial direction gives a point on the positive cone over the physical graph range. -/
def folded_slab_conic_ray_incidence : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 0 < Cartan.SharpContinuation.parameter dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ forward : Cartan.FoldedSlabRayCoordinates.Source → Cartan.AngularCylinder.Point 6, Cartan.FoldedSlabRayCoordinates.RayValues param sectionMap forward → ∀ (height : Cartan.Field ℝ) (field : Cartan.FoldedSlabRayCoordinates.Base → ℝ), (∀ logq label, label ∈ Cartan.SharpContinuation.labels → |height logq label| ≤ 1 / 2 ^ 23) → Cartan.FoldedSlabHeightIncidence.Representatives height field → Cartan.FoldedSlabHeightIncidence.Incidence forward field (Cartan.FoldedSlabHeightIncidence.sphereCone (Cartan.SharpContinuation.graphRange dim sectionMap height))

end Cartan.Spec
