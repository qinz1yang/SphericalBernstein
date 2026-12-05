import Cartan.Defs
import Mathlib.Analysis.InnerProductSpace.Rayleigh

namespace Cartan.Spec

/-- A real self-adjoint operator with a positive gap about zero has a two-sided inverse of norm at most the reciprocal gap. -/
def spectral_gap_reciprocal_inverse : Prop :=
  ∀ (Energy : Type) [NormedAddCommGroup Energy] [InnerProductSpace ℝ Energy] [CompleteSpace Energy] (operator : Energy →L[ℝ] Energy) (gap : ℝ), IsSelfAdjoint operator → 0 < gap → Disjoint (spectrum ℝ operator) (Set.Ioo (-gap) gap) → ∃ inverse : Energy →L[ℝ] Energy, inverse * operator = 1 ∧ operator * inverse = 1 ∧ ‖inverse‖ ≤ 1 / gap

end Cartan.Spec
