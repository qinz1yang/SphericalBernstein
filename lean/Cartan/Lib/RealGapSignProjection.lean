import Cartan.Lib.SpectralFormIndex
import Mathlib.Tactic

noncomputable section

namespace Cartan.Spectral

variable {Energy : Type*} [NormedAddCommGroup Energy] [InnerProductSpace ℝ Energy]
  [CompleteSpace Energy]

local notation "Op" => Energy →L[ℝ] Energy

theorem below_projection_of_sign (operator sign : Op) {scale gap : ℝ} (positive : 0 < gap)
    (adjoint : IsSelfAdjoint sign) (commutes : Commute operator sign) (square : sign * sign = 1)
    (bound : ‖scale • (1 : Op) - operator * sign‖ ≤ scale - gap) :
    IsBelowProjection operator 0 ((1 / 2 : ℝ) • (1 - sign)) := by
  let proj : Op := (1 / 2 : ℝ) • (1 - sign)
  have idempotent : (1 - sign) * (1 - sign) = (1 - sign) + (1 - sign) := calc
    (1 - sign) * (1 - sign) = 1 - sign - sign + sign * sign := by noncomm_ring
    _ = _ := by rw [square]; abel
  have double_proj (vector : Energy) : sign vector = vector - (2 : ℝ) • (proj vector) := by
    change sign vector = vector - (2 : ℝ) • ((1 / 2 : ℝ) • (vector - sign vector))
    norm_num [smul_smul]
  have coercive (vector : Energy) : gap * ‖vector‖ ^ 2 ≤ inner ℝ (operator (sign vector)) vector := by
    let error : Op := scale • (1 : Op) - operator * sign
    have form := (real_inner_le_norm (error vector) vector).trans <|
      mul_le_mul_of_nonneg_right ((error.le_opNorm vector).trans
        (mul_le_mul_of_nonneg_right bound (norm_nonneg vector))) (norm_nonneg vector)
    change inner ℝ (scale • vector - operator (sign vector)) vector ≤ _ at form
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at form
    nlinarith only [form]
  refine ⟨⟨?_, (IsSelfAdjoint.all (1 / 2 : ℝ)).smul ((IsSelfAdjoint.one _).sub adjoint)⟩,
    ((Commute.one_right operator).sub_right commutes).smul_right (1 / 2 : ℝ), ?_, ?_⟩
  · change ((1 / 2 : ℝ) • (1 - sign)) * ((1 / 2 : ℝ) • (1 - sign)) = _
    rw [smul_mul_assoc, mul_smul_comm, idempotent, ← two_smul ℝ (1 - sign)]
    norm_num [smul_smul]
  · intro vector fixed nonzero
    have flip : sign vector = -vector := by rw [double_proj, show proj vector = vector from fixed, two_smul]; abel
    have inequality := coercive vector
    rw [flip, map_neg, inner_neg_left] at inequality
    simp only [shiftedValue, zero_mul, sub_zero]
    linarith [mul_pos positive (sq_pos_of_pos (norm_pos_iff.mpr nonzero))]
  · intro vector killed
    have keep : sign vector = vector := by simpa [show proj vector = 0 from killed] using double_proj vector
    have inequality := coercive vector
    rw [keep] at inequality
    simp only [shiftedValue, zero_mul, sub_zero]
    exact (mul_nonneg positive.le (sq_nonneg _)).trans inequality

end Cartan.Spectral
