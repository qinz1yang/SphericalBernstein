import Cartan.Spec.spectral_gap_inverse_and_projection_stability
import Cartan.Spec.spectral_gap_reciprocal_inverse
import Cartan.Spec.spectral_inverse_neumann_gap
import Cartan.Spec.spectral_coercive_sign_of_inverse
import Cartan.Spec.spectral_below_projection_of_coercive_sign
import Cartan.Spec.spectral_sylvester_form_lower_bound
import Cartan.Spec.spectral_sign_difference_sylvester_residual

namespace Cartan.Glue

theorem spectral_gap_inverse_and_projection_stability :
    Cartan.Spec.spectral_gap_reciprocal_inverse →
    Cartan.Spec.spectral_inverse_neumann_gap →
    Cartan.Spec.spectral_coercive_sign_of_inverse →
    Cartan.Spec.spectral_below_projection_of_coercive_sign →
    Cartan.Spec.spectral_sylvester_form_lower_bound →
    Cartan.Spec.spectral_sign_difference_sylvester_residual →
    Cartan.Spec.spectral_gap_inverse_and_projection_stability := by
  intro inverseBound neumannGap coerciveSign belowProjection sylvesterBound residualBound
  intro Energy _ _ _ original perturbed gap originalSelf perturbedSelf gapPos originalGap small
  let variation := ‖perturbed - original‖
  let remaining := gap - variation
  have remainingPos : 0 < remaining := sub_pos.mpr small
  obtain ⟨originalInv, originalLeft, originalRight, originalNorm⟩ :=
    inverseBound Energy original gap originalSelf gapPos originalGap
  have perturbedGap := neumannGap Energy original perturbed originalInv gap gapPos
    originalLeft originalRight originalNorm small
  obtain ⟨perturbedInv, perturbedLeft, perturbedRight, perturbedNorm⟩ :=
    inverseBound Energy perturbed remaining perturbedSelf remainingPos perturbedGap
  obtain ⟨originalSign, originalSymm, originalSq, originalComm, originalLower⟩ :=
    coerciveSign Energy original originalInv gap originalSelf gapPos originalLeft originalNorm
  obtain ⟨perturbedSign, perturbedSymm, perturbedSq, perturbedComm, perturbedLower⟩ :=
    coerciveSign Energy perturbed perturbedInv remaining perturbedSelf remainingPos
      perturbedLeft perturbedNorm
  have lower := sylvesterBound Energy (perturbedSign * perturbed) (originalSign * original)
    (originalSign - perturbedSign) remaining gap ((perturbedSymm.commute_iff perturbedSelf).1 perturbedComm)
    ((originalSymm.commute_iff originalSelf).1 originalComm) perturbedLower originalLower
  have upper := residualBound Energy original perturbed originalSign perturbedSign
    originalSymm originalSq originalComm perturbedSymm perturbedSq perturbedComm
  have doubled : (remaining + gap) * ‖originalSign - perturbedSign‖ ≤ 2 * variation := lower.trans upper
  refine ⟨perturbedGap, ⟨perturbedInv, perturbedLeft, perturbedRight, perturbedNorm⟩, _, _,
    belowProjection Energy original originalSign gap gapPos originalSymm originalSq originalComm originalLower,
    belowProjection Energy perturbed perturbedSign remaining remainingPos perturbedSymm perturbedSq
      perturbedComm perturbedLower, ?_⟩
  rw [← smul_sub, show (1 - perturbedSign) - (1 - originalSign) = originalSign - perturbedSign by abel,
    norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  change 1 / 2 * ‖originalSign - perturbedSign‖ ≤ variation / (gap + remaining)
  apply (le_div_iff₀ (add_pos gapPos remainingPos)).2
  nlinarith only [doubled]

end Cartan.Glue
