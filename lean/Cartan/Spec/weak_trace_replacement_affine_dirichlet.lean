import Cartan.Defs
import Cartan.Lib.WeakTraceBallDirichlet

namespace Cartan.Spec

/-- On a bounded open set, a coercive smooth datum admits a weak solution with prescribed Sobolev boundary values. Its difference from the given field lies in the closure of compactly supported smooth tests in H¹. -/
def weak_trace_replacement_affine_dirichlet : Prop :=
  ∀ (dim : ℕ), 0 < dim → ∀ domain : Set (Cartan.Vec dim), IsOpen domain → Bornology.IsBounded domain → ∀ (datum : Cartan.WeakTraceBallApproximation.SmoothData dim) (constant : ℝ), 0 < constant → Cartan.WeakTraceBallDirichlet.CoerciveOnTests domain datum constant → ∀ (value : Cartan.Vec dim → ℝ) (derivative : Cartan.Vec dim → Cartan.Vec dim), MeasureTheory.MemLp value 2 (MeasureTheory.volume.restrict domain) → MeasureTheory.MemLp derivative 2 (MeasureTheory.volume.restrict domain) → DeGiorgi.HasWeakGrad derivative value domain → ∃ (replacement : Cartan.Vec dim → ℝ) (replacementGrad : Cartan.Vec dim → Cartan.Vec dim), Cartan.WeakTraceBallApproximation.WeakSolutionOn domain datum replacement replacementGrad ∧ DeGiorgi.MemH01 (replacement - value) domain

end Cartan.Spec
