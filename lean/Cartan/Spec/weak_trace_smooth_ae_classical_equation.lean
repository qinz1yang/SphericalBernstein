import Cartan.Defs
import Cartan.Lib.WeakTraceBallApproximation

namespace Cartan.Spec

/-- A given smooth scalar representative of a weak solution has classical gradient equal almost everywhere to the supplied weak gradient and satisfies the original equation pointwise on the open set. -/
def weak_trace_smooth_ae_classical_equation : Prop :=
  ∀ (dim : ℕ) (domain : Set (Cartan.Vec dim)) (data : Cartan.WeakTraceBallApproximation.SmoothData dim) (value : Cartan.Vec dim → ℝ) (derivative : Cartan.Vec dim → Cartan.Vec dim) (field : Cartan.Vec dim → ℝ), IsOpen domain → Cartan.WeakTraceBallApproximation.WeakSolutionOn domain data value derivative → ContDiffOn ℝ (⊤ : ℕ∞) field domain → Filter.EventuallyEq (MeasureTheory.ae (MeasureTheory.volume.restrict domain)) value field → Filter.EventuallyEq (MeasureTheory.ae (MeasureTheory.volume.restrict domain)) derivative (gradient field) ∧ ∀ point ∈ domain, -Cartan.EllipticRegularity.fieldDivergence (fun other => data.principal other (gradient field other)) point + data.potential point * field point = data.load point

end Cartan.Spec
