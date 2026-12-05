import Cartan.Defs
import Cartan.Lib.FoldedSlabRayCoordinates

namespace Cartan.Spec

/-- Subtract the lifted height from the offset in a given chart. The buffered zero carrier is the continuous graph image of the closed log interval times the unit matrix sphere and is therefore closed. -/
def folded_slab_chart_carrier : Prop :=
  ∀ (param : ℝ), 0 < param → ∀ (sectionMap : Cartan.Field (Cartan.Vec 4)) (height : Cartan.Field ℝ) (chart : Cartan.FoldedSlabRayCoordinates.Chart param sectionMap), (∀ point ∈ chart.forward '' Cartan.FoldedSlabRayCoordinates.domain, ‖point.2‖ = 1 → ‖(Cartan.AngularCylinder.grad chart.distance point).2‖ = 1) → ∀ field : Cartan.FoldedSlabRayCoordinates.Base → ℝ, Cartan.FoldedSlabRayCoordinates.HeightLift height field → (∀ logq label, label ∈ Cartan.SharpContinuation.labels → |height logq label| ≤ 1 / 2 ^ 23) → ∃ graph : Cartan.AngularCylinder.LevelGraph 6, Cartan.FoldedCoreSlab.Presents param sectionMap height graph

end Cartan.Spec
