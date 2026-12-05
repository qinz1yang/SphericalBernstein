import Cartan.Defs
import Cartan.Lib.FoldedBindingBarrierComparison

namespace Cartan.Spec

/-- Compare both signed height quotients using continuity, uniform decay, the interface bound, and an abstract cap on interior contact amplitudes. -/
def folded_binding_scalar_quotient_comparison : Prop :=
  ∀ (height : Cartan.Field ℝ), ContinuousOn (Function.uncurry height) (Set.univ ×ˢ Cartan.SharpContinuation.labels) → (∀ logq label, label ∈ Cartan.SharpContinuation.labels → height logq (-label) = -height logq label) → (∀ logq label, label ∈ Cartan.SharpContinuation.labels → |height logq label| ≤ 1 / 2 ^ 23) → (∀ eps : ℝ, 0 < eps → ∃ start : ℝ, ∀ logq label, start ≤ logq → label ∈ Set.Icc 0 (Real.pi / 6) → |height logq label| ≤ eps) → (∀ sign amp logq label : ℝ, Cartan.FoldedBindingBarrierComparison.signedContact height sign amp logq label → amp ≤ 1 / 2 ^ 20 → amp ≤ 2 / 2 ^ 30) → ∀ boundary : ℝ, 0 ≤ boundary → Cartan.FoldedSharpStripEstimates.HeightOn height {(11 : ℝ)} boundary → Cartan.FoldedSharpStripEstimates.HeightOn height (Set.Ici 11) (5 * max boundary (2 / 2 ^ 30))

end Cartan.Spec
