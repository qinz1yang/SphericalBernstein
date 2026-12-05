import Cartan.Defs
import Cartan.Lib.BindingGateMatrixDisk

namespace Cartan.Spec

/-- Invert a matrix projection whose displacement from the identity is one-half Lipschitz on the closed disk. In a smaller physical box every axial slice is exactly the graph of one scalar function with at most twice the original scalar Lipschitz bound. -/
def binding_polar_disk_graph_inverse : Prop :=
  ∀ (dim : ℕ) (surface : Cartan.FoldedGateImages.Surface dim) (width : ℝ) (bound : NNReal) (projection : Cartan.Vec 5 → Cartan.Vec 5) (vertical : Cartan.Vec 5 → ℝ), 0 < width → width < 1 / 4 → Cartan.BindingGateMatrixDisk.PolarDisk surface width bound projection vertical → ∃ height : Cartan.Vec 5 → ℝ, Cartan.BindingGateMatrixDisk.GraphOn surface (width / 8) (width / 2) height ∧ LipschitzOnWith (2 * bound) height (Metric.ball 0 (width / 8))

end Cartan.Spec
