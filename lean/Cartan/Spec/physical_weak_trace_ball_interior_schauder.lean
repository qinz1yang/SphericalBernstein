import Cartan.Defs
import Cartan.Lib.PhysicalWeakTraceLimit

namespace Cartan.Spec

/-- In dimension greater than two, a weak solution on the radius-two ball with C¹,¹⁄⁸ principal coefficients and C⁰,¹⁄⁸ potential and load has a C²,¹⁄⁸ representative on the radius-three-halves ball. The representative and its gradient agree almost everywhere there with the input scalar and weak gradient, respectively. -/
def physical_weak_trace_ball_interior_schauder : Prop :=
  ∀ (dim : ℕ), 2 < dim → ∀ (coeff : Cartan.PhysicalHessianEnergyCore.BallCoefficients dim) (load value : Cartan.Vec dim → ℝ) (derivative : Cartan.Vec dim → Cartan.Vec dim) (bound : ℝ), Cartan.EllipticRegularity.HolderJetBound (Cartan.PhysicalSchauderAtlas.ball dim 2) 0 (1 / 8) bound load → Cartan.PhysicalWeakTraceLimit.WeakPair 2 value derivative → Cartan.PhysicalWeakTraceLimit.WeakEquation coeff load value derivative → ∃ (representative : Cartan.Vec dim → ℝ) (constant : ℝ), Cartan.EllipticRegularity.HolderJetBound (Cartan.PhysicalSchauderAtlas.ball dim (3 / 2)) 2 (1 / 8) constant representative ∧ (∀ᵐ point ∂(MeasureTheory.volume.restrict (Cartan.PhysicalSchauderAtlas.ball dim (3 / 2))), value point = representative point) ∧ (∀ᵐ point ∂(MeasureTheory.volume.restrict (Cartan.PhysicalSchauderAtlas.ball dim (3 / 2))), derivative point = gradient representative point)

end Cartan.Spec
