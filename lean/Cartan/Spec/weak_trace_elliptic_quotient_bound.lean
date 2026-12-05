import Cartan.Defs
import Cartan.Lib.OrderedWeakDerivatives

namespace Cartan.Spec

/-- For a divergence equation with a locally square-integrable source and weak gradient, a continuously differentiable elliptic principal coefficient gives uniform interior L² bounds on coordinate difference quotients of each gradient component. -/
def weak_trace_elliptic_quotient_bound : Prop :=
  ∀ (dim : ℕ) (domain : Set (Cartan.Vec dim)) (principal : Cartan.Vec dim → Cartan.Vec dim →L[ℝ] Cartan.Vec dim) (lower : ℝ) (value : Cartan.Vec dim → ℝ) (derivative : Cartan.Vec dim → Cartan.Vec dim) (source : Cartan.Vec dim → ℝ), IsOpen domain → ContDiffOn ℝ 1 principal domain → 0 < lower → (∀ point ∈ domain, ∀ direction : Cartan.Vec dim, lower * ‖direction‖ ^ 2 ≤ inner ℝ (principal point direction) direction) → Cartan.OrderedWeakDerivatives.PrincipalEquation domain principal value derivative source → ∀ component : Fin dim, Cartan.OrderedWeakDerivatives.QuotientsBounded domain (fun point => derivative point component)

end Cartan.Spec
