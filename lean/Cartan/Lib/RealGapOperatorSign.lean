import Cartan.Lib.RealGapInverseBound
import Cartan.Lib.RealGapSquareRoot

noncomputable section

namespace Cartan.Spectral

variable {Energy : Type*} [NormedAddCommGroup Energy] [InnerProductSpace ℝ Energy]
  [CompleteSpace Energy]

local notation "Op" => Energy →L[ℝ] Energy

theorem exists_sign_of_inverse_bound (unit : Opˣ) (adjoint : IsSelfAdjoint (unit : Op))
    {gap scale : ℝ} (positive : 0 < gap) (gap_le : gap ≤ scale)
    (upper : ‖(unit : Op)‖ ≤ scale) (inverse_bound : ‖(↑unit⁻¹ : Op)‖ ≤ 1 / gap) :
    ∃ sign : Op, IsSelfAdjoint sign ∧ Commute (unit : Op) sign ∧ sign * sign = 1 ∧
      ‖scale • (1 : Op) - (unit : Op) * sign‖ ≤ scale - gap := by
  have scale_pos := positive.trans_le gap_le
  let scaled : Op := scale⁻¹ • (unit : Op)
  have unscale : scale • scaled = (unit : Op) := by simp [scaled, smul_smul, scale_pos.ne']
  have scale_norm (vector : Energy) : ‖scaled vector‖ = scale⁻¹ * ‖(unit : Op) vector‖ := by
    change ‖scale⁻¹ • (unit : Op) vector‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr scale_pos)]
  have scaled_norm : ‖scaled‖ ≤ 1 := by
    rw [show ‖scaled‖ = scale⁻¹ * ‖(unit : Op)‖ by
      simp only [scaled, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr scale_pos)]]
    calc scale⁻¹ * ‖(unit : Op)‖ ≤ scale⁻¹ * scale :=
          mul_le_mul_of_nonneg_left upper (inv_nonneg.mpr scale_pos.le)
      _ = 1 := inv_mul_cancel₀ scale_pos.ne'
  have scaled_lower (vector : Energy) : gap / scale * ‖vector‖ ≤ ‖scaled vector‖ := by
    rw [scale_norm, div_eq_inv_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (lower_norm_of_inverse_bound positive inverse_bound vector)
      (inv_nonneg.mpr scale_pos.le)
  have scaled_sa : IsSelfAdjoint scaled := (IsSelfAdjoint.all _).smul adjoint
  have ratio_pos := div_pos positive scale_pos
  have ratio_le : gap / scale ≤ 1 := (div_le_one scale_pos).mpr gap_le
  have bound := norm_one_sub_square_of_lower_bound scaled scaled_sa ratio_pos.le ratio_le
    scaled_norm scaled_lower
  obtain ⟨root, root_sa, commute, root_sq, root_bound⟩ := exists_commuting_square_root_near_one
    scaled scaled_sa (radius := 1 - gap / scale) (by linarith) (by linarith) (by nlinarith only [bound])
  let modulus : Op := scale • root
  have modulus_sa : IsSelfAdjoint modulus := (IsSelfAdjoint.all _).smul root_sa
  have modulus_comm : Commute (unit : Op) modulus := by
    rw [← unscale]
    exact (commute.smul_left scale).smul_right scale
  have modulus_sq : modulus * modulus = (unit : Op) * (unit : Op) := calc
    modulus * modulus = scale • (scale • (root * root)) := by rw [smul_mul_assoc, mul_smul_comm]
    _ = (scale • scaled) * (scale • scaled) := by
      rw [root_sq, pow_two]
      conv_rhs => rw [smul_mul_assoc, mul_smul_comm]
    _ = _ := by rw [unscale]
  let sign : Op := modulus * (↑unit⁻¹ : Op)
  have inv_sa : IsSelfAdjoint (↑unit⁻¹ : Op) := by
    simpa only [Ring.inverse_unit] using adjoint.ringInverse
  have inv_comm : Commute modulus (↑unit⁻¹ : Op) := modulus_comm.symm.units_inv_right
  have sign_comm : Commute (unit : Op) sign := modulus_comm.mul_right
    (Commute.refl (unit : Op)).units_inv_right
  have product : (unit : Op) * sign = modulus := by rw [sign_comm.eq]; simp [sign, mul_assoc]
  refine ⟨sign, (IsSelfAdjoint.commute_iff modulus_sa inv_sa).mp inv_comm, sign_comm, ?_, ?_⟩
  · change (modulus * (↑unit⁻¹ : Op)) * (modulus * (↑unit⁻¹ : Op)) = 1
    rw [← pow_two, inv_comm.mul_pow, pow_two modulus, modulus_sq, pow_two, ← mul_assoc]
    simp
  · rw [product, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos scale_pos]
    calc scale * ‖1 - root‖ ≤ scale * (1 - gap / scale) := mul_le_mul_of_nonneg_left root_bound scale_pos.le
      _ = scale - gap := by field_simp

end Cartan.Spectral
