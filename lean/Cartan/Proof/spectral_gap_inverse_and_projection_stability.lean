import Cartan.Spec.spectral_gap_inverse_and_projection_stability
import Cartan.Lib.RealGapOperatorSign
import Cartan.Lib.RealGapSignProjection
import Cartan.Lib.RealGapSignComparison

namespace Cartan.Proof

open Cartan.Spectral

theorem spectral_gap_inverse_and_projection_stability :
    Cartan.Spec.spectral_gap_inverse_and_projection_stability := by
  intro Energy _ _ _ original perturbed gap original_sa perturbed_sa positive excluded small
  have remaining_pos := sub_pos.mpr small
  have new_gap := gap_of_norm_perturbation original perturbed original_sa positive excluded small
  obtain ⟨old, rfl, old_bound⟩ := unit_with_inverse_bound_of_gap original original_sa positive excluded
  obtain ⟨new, rfl, new_bound⟩ := unit_with_inverse_bound_of_gap perturbed perturbed_sa remaining_pos new_gap
  let remaining := gap - ‖(new : Energy →L[ℝ] Energy) - old‖
  let scale := max (max ‖(old : Energy →L[ℝ] Energy)‖ ‖(new : Energy →L[ℝ] Energy)‖) gap
  have gap_le : gap ≤ scale := le_max_right _ _
  have old_le : ‖(old : Energy →L[ℝ] Energy)‖ ≤ scale := (le_max_left _ _).trans (le_max_left _ _)
  have new_le : ‖(new : Energy →L[ℝ] Energy)‖ ≤ scale := (le_max_right _ _).trans (le_max_left _ _)
  have remaining_le : remaining ≤ scale := (sub_le_self gap (norm_nonneg _)).trans gap_le
  obtain ⟨before, before_sa, comm_before, before_sq, before_bound⟩ :=
    exists_sign_of_inverse_bound old original_sa positive gap_le old_le old_bound
  obtain ⟨after, after_sa, comm_after, after_sq, after_bound⟩ :=
    exists_sign_of_inverse_bound new perturbed_sa remaining_pos remaining_le new_le new_bound
  refine ⟨new_gap, ⟨↑new⁻¹, new.inv_mul, new.mul_inv, new_bound⟩, _, _,
    below_projection_of_sign _ _ positive before_sa comm_before before_sq before_bound,
    below_projection_of_sign _ _ remaining_pos after_sa comm_after after_sq after_bound, ?_⟩
  exact sign_projection_norm_sub_le _ _ _ _ (add_pos positive remaining_pos) (positive.le.trans gap_le)
    before_sa after_sa comm_before comm_after before_sq after_sq before_bound after_bound

end Cartan.Proof
