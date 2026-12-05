import Cartan.Defs
import Cartan.Lib.OffBindingGraphBoxes

namespace Cartan.Spec

/-- An embedded sphere given throughout a sphere box by a bounded Lipschitz scalar graph has a smooth graph height and a regular embedded patch on the radius-three ball. Its gradient norm is bounded by the supplied Lipschitz constant. -/
def sphere_box_lipschitz_graph_regular : Prop :=
  ∀ (dim : ℕ) (box : Cartan.OffBindingGraphBoxes.SphereBox dim) (surface : Cartan.FoldedGateImages.Surface dim) (height : Cartan.Vec (dim + 4) → ℝ) (constant : NNReal), Cartan.FoldedCenterPreparation.SphereImage dim (surface : Set _) → LipschitzOnWith constant height (Metric.ball 0 3) → (∀ base ∈ Metric.ball 0 3, |height base| ≤ 1) → (∀ base ∈ Metric.ball 0 3, ∀ amplitude ∈ Set.Ioo (-2 : ℝ) 2, box.place (base, amplitude) ∈ Cartan.Round.inSpace (surface : Set _) ↔ amplitude = height base) → box.GraphOn surface height (constant : ℝ)

end Cartan.Spec
