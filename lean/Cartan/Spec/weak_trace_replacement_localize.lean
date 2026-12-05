import Cartan.Defs
import Cartan.Lib.WeakTraceBallDirichlet

namespace Cartan.Spec

/-- Restricting a weak pair and its equation to an open subset of the radius-two ball preserves both L² memberships and the weak gradient. The residual vanishes on each smooth test compactly supported in that subset. -/
def weak_trace_replacement_localize : Prop :=
  ∀ (dim : ℕ) (domain : Set (Cartan.Vec dim)), IsOpen domain → domain ⊆ Cartan.PhysicalSchauderAtlas.ball dim 2 → ∀ (coeff : Cartan.PhysicalHessianEnergyCore.BallCoefficients dim) (load value : Cartan.Vec dim → ℝ) (derivative : Cartan.Vec dim → Cartan.Vec dim), Cartan.PhysicalWeakTraceLimit.WeakPair 2 value derivative → Cartan.PhysicalWeakTraceLimit.WeakEquation coeff load value derivative → MeasureTheory.MemLp value 2 (MeasureTheory.volume.restrict domain) ∧ MeasureTheory.MemLp derivative 2 (MeasureTheory.volume.restrict domain) ∧ DeGiorgi.HasWeakGrad derivative value domain ∧ ∀ probe : Cartan.Vec dim → ℝ, DeGiorgi.IsSmoothTestOn domain probe → Cartan.WeakTraceBallDirichlet.residual domain coeff.principal coeff.potential load value derivative probe = 0

end Cartan.Spec
