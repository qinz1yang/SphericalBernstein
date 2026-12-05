import Cartan.Defs
import Cartan.Lib.SpectralFormIndex

namespace Cartan.Spec

/-- A self-adjoint perturbation of norm less than the original gap leaves a gap of at least the difference and gives a two-sided inverse with the reciprocal norm bound. The negative orthogonal spectral projections differ in norm by at most the perturbation norm divided by the sum of the two guaranteed gaps. -/
def spectral_gap_inverse_and_projection_stability : Prop :=
  ∀ (Energy : Type) [NormedAddCommGroup Energy] [InnerProductSpace ℝ Energy] [CompleteSpace Energy] (original perturbed : Energy →L[ℝ] Energy) (gap : ℝ), IsSelfAdjoint original → IsSelfAdjoint perturbed → 0 < gap → Disjoint (spectrum ℝ original) (Set.Ioo (-gap) gap) → ‖perturbed - original‖ < gap → let variation := ‖perturbed - original‖; let remaining := gap - variation; Disjoint (spectrum ℝ perturbed) (Set.Ioo (-remaining) remaining) ∧ (∃ inverse : Energy →L[ℝ] Energy, inverse * perturbed = 1 ∧ perturbed * inverse = 1 ∧ ‖inverse‖ ≤ 1 / remaining) ∧ ∃ before after : Energy →L[ℝ] Energy, Cartan.Spectral.IsBelowProjection original 0 before ∧ Cartan.Spectral.IsBelowProjection perturbed 0 after ∧ ‖after - before‖ ≤ variation / (gap + remaining)

end Cartan.Spec
