import Cartan.Defs
import Cartan.Lib.OffBindingRayFeet

namespace Cartan.Spec

/-- Every off-binding foot centers an injective smooth sphere box for the entire open normalized amplitude interval. Its base chart is Lipschitz on the radius-three ball and stays in a smaller closed axial disk. -/
def folded_off_binding_ray_foot_chart : Prop :=
  ∀ (dim : ℕ), 1 ≤ dim → ∀ (param : ℝ) (sectionMap : Cartan.Field (Cartan.Vec 4)) (ray : Cartan.FoldedDoubledRayAtlas.RayMap), Cartan.FoldedDoubledRayAtlas.Forward param sectionMap ray → Cartan.FoldedDoubledRayAtlas.Coordinates ray → ∀ anchor : Cartan.OffBindingRayFeet.Foot dim, ‖anchor.1‖ < 1 → ∃ (box : Cartan.OffBindingGraphBoxes.SphereBox dim) (feet : Cartan.Vec (dim + 4) → Cartan.OffBindingRayFeet.Foot dim) (cutoff : ℝ) (constant : NNReal), feet 0 = anchor ∧ 0 ≤ cutoff ∧ cutoff < 1 ∧ Set.MapsTo feet (Metric.ball 0 3) (Cartan.OffBindingRayFeet.disk dim cutoff) ∧ LipschitzOnWith constant feet (Metric.ball 0 3) ∧ ∀ base ∈ Metric.ball 0 4, ∀ amplitude ∈ Set.Ioo (-2 : ℝ) 2, box.place (base, amplitude) = Cartan.OffBindingRayFeet.place ray (feet base) amplitude

end Cartan.Spec
