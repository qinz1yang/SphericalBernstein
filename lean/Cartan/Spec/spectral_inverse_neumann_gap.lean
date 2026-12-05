import Cartan.Defs
import Mathlib.Analysis.Normed.Algebra.Spectrum

namespace Cartan.Spec

/-- An inverse norm bound at zero excludes the remaining open interval from the spectrum after a perturbation smaller than the gap. -/
def spectral_inverse_neumann_gap : Prop :=
  ∀ (Energy : Type) [NormedAddCommGroup Energy] [InnerProductSpace ℝ Energy] [CompleteSpace Energy] (original perturbed inverse : Energy →L[ℝ] Energy) (gap : ℝ), 0 < gap → inverse * original = 1 → original * inverse = 1 → ‖inverse‖ ≤ 1 / gap → ‖perturbed - original‖ < gap → Disjoint (spectrum ℝ perturbed) (Set.Ioo (-(gap - ‖perturbed - original‖)) (gap - ‖perturbed - original‖))

end Cartan.Spec
