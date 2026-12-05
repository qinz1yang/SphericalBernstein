import Cartan.Defs
import Cartan.Lib.BindingSpeedEstimates

namespace Cartan.Spec

/-- If two vector fields have norm at most one and both first differentials are bounded by multiples of the same weight, their inner product has a first differential bounded by a multiple of that weight. -/
def folded_binding_pairing_differential : Prop :=
  ∀ (amb : ℕ) (weight : ℝ → ℝ) (column normal : Cartan.Field (Cartan.Vec amb)), (∀ logq, 0 ≤ logq → ∀ label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6), ‖column logq label‖ ≤ 1 ∧ ‖normal logq label‖ ≤ 1) → Cartan.BindingSpeedEstimates.ScaledDifferential weight column → Cartan.BindingSpeedEstimates.ScaledDifferential weight normal → Cartan.BindingSpeedEstimates.ScaledDifferential weight (Cartan.BindingSpeedEstimates.pairing column normal)

end Cartan.Spec
