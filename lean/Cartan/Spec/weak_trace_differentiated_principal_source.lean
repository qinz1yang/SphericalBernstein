import Cartan.Defs
import Cartan.Lib.OrderedWeakDerivatives

namespace Cartan.Spec

/-- If the ordered weak derivatives through order m+1 are locally in L², every order-m derivative of a weak solution for smooth data satisfies a principal divergence equation with a locally L² source. -/
def weak_trace_differentiated_principal_source : Prop :=
  ∀ (dim : ℕ) (domain : Set (Cartan.Vec dim)) (data : Cartan.WeakTraceBallApproximation.SmoothData dim) (value : Cartan.Vec dim → ℝ) (derivative : Cartan.Vec dim → Cartan.Vec dim), IsOpen domain → Cartan.WeakTraceBallApproximation.WeakSolutionOn domain data value derivative → ∀ word : List (Fin dim), (∀ indices : List (Fin dim), indices.length ≤ word.length + 1 → ∃ field : Cartan.Vec dim → ℝ, Cartan.OrderedWeakDerivatives.HasL2Derivative domain value indices field) → ∃ (field : Cartan.Vec dim → ℝ) (fieldGrad : Cartan.Vec dim → Cartan.Vec dim) (source : Cartan.Vec dim → ℝ), Cartan.OrderedWeakDerivatives.HasL2Derivative domain value word field ∧ Cartan.OrderedWeakDerivatives.PrincipalEquation domain data.principal field fieldGrad source

end Cartan.Spec
