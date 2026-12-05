import Cartan.Defs
import Cartan.Lib.BindingGateMatrixDisk

namespace Cartan.Spec

/-- Lift a uniformly bounded smooth family of matrix graphs by the axial sphere to one physical sheet window at each binding point. A single globally smooth coordinate reads back the entire outer chart ball and the inner ball captures every surface point in the window. -/
def binding_disk_graph_sheet_window : Prop :=
  ∀ (dim : ℕ) (surfaces : ℕ → Cartan.FoldedGateImages.Surface dim) (heights : ℕ → Cartan.Vec 5 → ℝ) (radius slab : ℝ), 1 ≤ dim → 0 < radius → radius < 1 / 4 → 0 < slab → slab < 1 / 4 → (∀ index, Cartan.BindingGateMatrixDisk.GraphOn (surfaces index) radius slab (heights index)) → (∀ index, ContDiffOn ℝ Cartan.DivergenceJets.smoothOrder (heights index) (Metric.ball 0 radius)) → (∀ order : ℕ, ∃ constant : ℝ, ∀ index, ∀ matrix ∈ Metric.ball 0 (radius / 2), ‖iteratedFDeriv ℝ order (heights index) matrix‖ ≤ constant) → ∀ point ∈ Cartan.FoldedGateSheetLimits.binding dim, Cartan.FoldedGateSheetLimits.BoundedSheetsAt surfaces point

end Cartan.Spec
