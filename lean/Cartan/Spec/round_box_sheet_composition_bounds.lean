import Cartan.Defs
import Cartan.Lib.OffBindingGraphBoxes

namespace Cartan.Spec

/-- Uniform bounds of every order for scalar heights on the inner ball give uniform bounds of every order for their parametrizations in a fixed smooth sphere box. -/
def round_box_sheet_composition_bounds : Prop :=
  ∀ (dim : ℕ) (box : Cartan.OffBindingGraphBoxes.SphereBox dim) (heights : ℕ → Cartan.Vec (dim + 4) → ℝ), (∀ index, ContDiffOn ℝ Cartan.Round.smoothOrder (heights index) (Metric.ball 0 3) ∧ ∀ base ∈ Metric.ball 0 3, |heights index base| ≤ 1) → (∀ order : ℕ, ∃ bound : ℝ, ∀ index, ∀ base ∈ Metric.ball 0 2, ‖iteratedFDeriv ℝ order (heights index) base‖ ≤ bound) → ∀ order : ℕ, ∃ bound : ℝ, ∀ index, ∀ base ∈ Metric.ball 0 2, ‖iteratedFDeriv ℝ order (box.sheet (heights index)) base‖ ≤ bound

end Cartan.Spec
