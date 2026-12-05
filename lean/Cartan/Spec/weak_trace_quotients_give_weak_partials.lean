import Cartan.Defs
import Cartan.Lib.OrderedWeakDerivatives

namespace Cartan.Spec

/-- Uniform interior L² bounds on the coordinate difference quotients of a locally square-integrable function yield locally square-integrable weak partial derivatives on the open set. -/
def weak_trace_quotients_give_weak_partials : Prop :=
  ∀ (dim : ℕ) (domain : Set (Cartan.Vec dim)) (value : Cartan.Vec dim → ℝ), IsOpen domain → Cartan.OrderedWeakDerivatives.LocalL2 domain value → Cartan.OrderedWeakDerivatives.QuotientsBounded domain value → ∀ direction : Fin dim, ∃ field : Cartan.Vec dim → ℝ, Cartan.OrderedWeakDerivatives.LocalL2 domain field ∧ DeGiorgi.HasWeakPartialDeriv direction field value domain

end Cartan.Spec
