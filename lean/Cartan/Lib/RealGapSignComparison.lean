import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic

noncomputable section

namespace Cartan.Spectral

variable {Energy : Type*} [NormedAddCommGroup Energy] [InnerProductSpace ℝ Energy]
  [CompleteSpace Energy]

local notation "Op" => Energy →L[ℝ] Energy

private theorem norm_involution_le_one {sign : Op} (adjoint : IsSelfAdjoint sign)
    (square : sign * sign = 1) : ‖sign‖ ≤ 1 := by
  have norm_sq := CStarRing.norm_star_mul_self (x := sign)
  rw [adjoint.star_eq, square] at norm_sq
  have norm_one_le : ‖(1 : Op)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  nlinarith only [norm_sq, norm_one_le, norm_nonneg sign]

theorem sign_projection_norm_sub_le (original perturbed before after : Op)
    {scale gap remaining : ℝ} (positive : 0 < gap + remaining) (scale_nonneg : 0 ≤ scale)
    (before_sa : IsSelfAdjoint before) (after_sa : IsSelfAdjoint after)
    (comm_before : Commute original before) (comm_after : Commute perturbed after)
    (before_sq : before * before = 1) (after_sq : after * after = 1)
    (before_bound : ‖scale • (1 : Op) - original * before‖ ≤ scale - gap)
    (after_bound : ‖scale • (1 : Op) - perturbed * after‖ ≤ scale - remaining) :
    ‖(1 / 2 : ℝ) • (1 - after) - (1 / 2 : ℝ) • (1 - before)‖ ≤
      ‖perturbed - original‖ / (gap + remaining) := by
  let delta := after - before
  let error := perturbed - original
  let left := scale • (1 : Op) - perturbed * after
  let right := scale • (1 : Op) - original * before
  have identity : (perturbed * after) * delta + delta * (original * before) =
      error - after * error * before := by
    calc
      _ = perturbed * (after * after) - (after * perturbed) * before + after * (original * before) -
          (before * original) * before := by rw [← comm_after.eq]; dsimp [delta]; noncomm_ring
      _ = _ := by rw [← comm_before.eq, mul_assoc original before before, after_sq, before_sq];
                  dsimp [error]; noncomm_ring
  have scaled_identity : (scale + scale) • delta =
      (left * delta + delta * right) + (error - after * error * before) := by
    rw [← identity, add_smul]
    dsimp only [left, right]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    abel
  have before_norm := norm_involution_le_one before_sa before_sq
  have after_norm := norm_involution_le_one after_sa after_sq
  have left_mul : ‖left * delta‖ ≤ (scale - remaining) * ‖delta‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right after_bound (norm_nonneg _))
  have right_mul : ‖delta * right‖ ≤ ‖delta‖ * (scale - gap) :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left before_bound (norm_nonneg _))
  have error_left : ‖after * error‖ ≤ ‖error‖ := (norm_mul_le _ _).trans <| by
    simpa using mul_le_mul_of_nonneg_right after_norm (norm_nonneg error)
  have error_both : ‖after * error * before‖ ≤ ‖error‖ := (norm_mul_le _ _).trans <| by
    simpa using mul_le_mul error_left before_norm (norm_nonneg _) (norm_nonneg _)
  have estimate := (norm_add_le (left * delta + delta * right) (error - after * error * before)).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add left_mul right_mul))
      ((norm_sub_le _ _).trans (add_le_add (le_refl ‖error‖) error_both)))
  rw [← scaled_identity, norm_smul, Real.norm_eq_abs, abs_of_nonneg (add_nonneg scale_nonneg scale_nonneg)] at estimate
  rw [← smul_sub, sub_sub_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : 0 < (1 / 2 : ℝ)), norm_sub_rev, le_div_iff₀ positive]
  change 1 / 2 * ‖delta‖ * (gap + remaining) ≤ ‖error‖
  nlinarith only [estimate]

end Cartan.Spectral
