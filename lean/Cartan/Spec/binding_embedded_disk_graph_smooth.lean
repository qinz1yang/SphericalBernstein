import Cartan.Defs
import Cartan.Lib.BindingGateMatrixDisk

namespace Cartan.Spec

/-- If a smooth embedded sphere in a physical binding box is the axial lift of a Lipschitz matrix graph, its scalar graph function is smooth throughout the matrix ball, including its center and eigenvalue walls. -/
def binding_embedded_disk_graph_smooth : Prop :=
  ∀ (dim : ℕ) (surface : Cartan.FoldedGateImages.Surface dim) (radius slab : ℝ) (height : Cartan.Vec 5 → ℝ) (bound : NNReal), 1 ≤ dim → 0 < radius → radius < 1 / 4 → 0 < slab → slab < 1 / 4 → Cartan.FoldedCenterPreparation.SphereImage dim (surface : Set _) → Cartan.BindingGateMatrixDisk.GraphOn surface radius slab height → LipschitzOnWith bound height (Metric.ball 0 radius) → ContDiffOn ℝ Cartan.DivergenceJets.smoothOrder height (Metric.ball 0 radius)

end Cartan.Spec
