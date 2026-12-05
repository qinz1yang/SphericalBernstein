import Cartan.Defs
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.Adjoint

namespace Cartan.Spec

/-- A bounded symmetric bilinear form on a real inner product test space has a unique self-adjoint representative on its Hilbert completion. Its operator norm satisfies the original form bound. -/
def spectral_riesz_on_energy_completion : Prop :=
  ∀ (Test : Type) [NormedAddCommGroup Test] [InnerProductSpace ℝ Test] (form : Test →ₗ[ℝ] Test →ₗ[ℝ] ℝ) (bound : ℝ), 0 ≤ bound → (∀ first second, form first second = form second first) → (∀ first second, |form first second| ≤ bound * ‖first‖ * ‖second‖) → ∃! operator : UniformSpace.Completion Test →L[ℝ] UniformSpace.Completion Test, IsSelfAdjoint operator ∧ ‖operator‖ ≤ bound ∧ ∀ first second : Test, inner ℝ (operator (first : UniformSpace.Completion Test)) (second : UniformSpace.Completion Test) = form first second

end Cartan.Spec
