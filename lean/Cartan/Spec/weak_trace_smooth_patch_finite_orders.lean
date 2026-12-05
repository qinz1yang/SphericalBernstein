import Cartan.Defs
import Cartan.Lib.WeakTraceBallApproximation

namespace Cartan.Spec

/-- If on every compactly contained ball a function admits a representative of each finite differentiability order, it admits one smooth representative on the open set. -/
def weak_trace_smooth_patch_finite_orders : Prop :=
  ∀ (dim : ℕ) (domain : Set (Cartan.Vec dim)) (value : Cartan.Vec dim → ℝ), IsOpen domain → (∀ (center : Cartan.Vec dim) (radius : ℝ), 0 < radius → Metric.closedBall center radius ⊆ domain → ∀ order : ℕ, ∃ field : Cartan.Vec dim → ℝ, ContDiff ℝ order field ∧ Filter.EventuallyEq (MeasureTheory.ae (MeasureTheory.volume.restrict (Metric.ball center radius))) value field) → ∃ field : Cartan.Vec dim → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) field domain ∧ Filter.EventuallyEq (MeasureTheory.ae (MeasureTheory.volume.restrict domain)) value field

end Cartan.Spec
