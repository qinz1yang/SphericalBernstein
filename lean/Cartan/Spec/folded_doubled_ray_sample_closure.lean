import Cartan.Defs
import Cartan.Lib.FoldedDoubledRayAtlas

namespace Cartan.Spec

/-- For a continuous lifted height in the closed half-width band, the unit-sphere level set in the chart is the ambient closure of the regular-time samples on both sheets. -/
def folded_doubled_ray_sample_closure : Prop :=
  ∀ (param : ℝ), 0 < param → ∀ (sectionMap : Cartan.Field (Cartan.Vec 4)) (ray : Cartan.FoldedDoubledRayAtlas.RayMap), Cartan.FoldedDoubledRayAtlas.Forward param sectionMap ray → ∀ (chart : Cartan.FoldedDoubledRayAtlas.Coordinates ray) (height : Cartan.Field ℝ) (lift : Cartan.AngularCylinder.Point 5 → ℝ), Cartan.FoldedDoubledRayAtlas.HeightValues param height lift → ContinuousOn lift Cartan.FoldedDoubledRayAtlas.puncturedBase → (∀ logq label, label ∈ Cartan.SharpContinuation.labels → |height logq label| ≤ 1 / 2 ^ 23) → {point : Cartan.AngularCylinder.Point 6 | point ∈ chart.tube ∧ ‖point.2‖ = 1 ∧ chart.distance point = lift (chart.foot point)} = closure (Cartan.FoldedDoubledRayAtlas.samples param sectionMap height)

end Cartan.Spec
