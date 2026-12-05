import Cartan.Defs
import Cartan.Lib.BindingGateMatrixDisk

namespace Cartan.Spec

/-- For the reduced area equation on a matrix ball, common first-jet bounds and a fixed smooth physical force give uniform bounds at each order on the half ball. The constant works for every graph and every signed source multiplier of magnitude at most one. -/
def binding_reduced_graph_interior_jets : Prop :=
  ∀ (dim : ℕ) (force : Cartan.Vec (dim + 6) → ℝ) (axis : Cartan.Vec dim) (radius : ℝ) (bound : NNReal), 2 ≤ dim → ContDiff ℝ Cartan.DivergenceJets.smoothOrder force → ‖axis‖ = 1 → 0 < radius → radius < 1 / 4 → ∀ order : ℕ, ∃ constant : ℝ, ∀ (height : Cartan.Vec 5 → ℝ) (scale : ℝ), |scale| ≤ 1 → ContDiffOn ℝ Cartan.DivergenceJets.smoothOrder height (Metric.ball 0 radius) → (∀ matrix ∈ Metric.ball 0 radius, |height matrix| ≤ 1 / 4) → LipschitzOnWith bound height (Metric.ball 0 radius) → Cartan.BindingGateMatrixDisk.DiskEquation force axis scale radius height → ∀ matrix ∈ Metric.ball 0 (radius / 2), ‖iteratedFDeriv ℝ order height matrix‖ ≤ constant

end Cartan.Spec
