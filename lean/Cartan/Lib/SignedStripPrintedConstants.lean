import Cartan.Lib.SignedRadialStrips

namespace Cartan.AngularCylinder

theorem stripHeight_le_printed {speed curvature traceSize divisor energy force : ℝ}
    (speed_lo : 1 ≤ speed) (speed_hi : speed ≤ 2) (curvature_hi : curvature ≤ 5)
    (trace_hi : traceSize ≤ 31) (divisor_hi : divisor ≤ 64)
    (energy_nonneg : 0 ≤ energy) (force_nonneg : 0 ≤ force) :
    stripHeight speed curvature traceSize (1 / 256) divisor energy force ≤
      (129 / 128) * (1 / 2 ^ 41 + 2 ^ 17 * energy) + force / 2048 := by
  let response := stripResponse speed curvature (1 / 256)
  let denom := response - traceSize * (1 / 256 : ℝ) ^ 2
  have speed_sq : speed ^ 2 ≤ 4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr speed_hi) (show 0 ≤ 2 + speed by linarith)]
  have speed_pos : 0 < speed := by linarith
  have main_term : (225 / 1024 : ℝ) ≤ (15 / 16 : ℝ) ^ 2 / speed ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos speed_pos)).2
    linarith only [speed_sq]
  have response_lo : (1 / 8 : ℝ) ≤ response := by
    dsimp [response, stripResponse]
    linarith only [main_term, curvature_hi]
  have denom_pos : 0 < denom := by
    dsimp [denom]
    linarith only [response_lo, trace_hi]
  have response_coeff : response ≤ (129 / 128) * denom := by
    dsimp [denom]
    linarith only [response_lo, trace_hi]
  have force_coeff : (1 + speed) * (1 / 256 : ℝ) ^ 2 ≤ denom / 2048 := by
    dsimp [denom]
    linarith only [response_lo, speed_hi, trace_hi]
  have root_le : Real.sqrt (2 ^ 18 * divisor / (1 / 256)) ≤ 2 ^ 16 := by
    apply (Real.sqrt_le_left (by norm_num)).2
    linarith only [divisor_hi]
  let slice := 1 / 2 ^ 41 + 2 * Real.sqrt (2 ^ 18 * divisor / (1 / 256)) * energy
  let upper := 1 / 2 ^ 41 + 2 ^ 17 * energy
  have slice_le : slice ≤ upper := by
    dsimp [slice, upper]
    linarith only [mul_le_mul_of_nonneg_right root_le energy_nonneg]
  have upper_nonneg : 0 ≤ upper := by dsimp [upper]; positivity
  change (response * slice + (1 + speed) * force * (1 / 256 : ℝ) ^ 2) / denom ≤
    (129 / 128) * upper + force / 2048
  apply (div_le_iff₀ denom_pos).2
  calc
    _ ≤ response * upper + ((1 + speed) * (1 / 256 : ℝ) ^ 2) * force := by
      rw [mul_right_comm (1 + speed) force]
      exact add_le_add (mul_le_mul_of_nonneg_left slice_le (by linarith only [response_lo])) le_rfl
    _ ≤ ((129 / 128) * denom) * upper + (denom / 2048) * force :=
      add_le_add (mul_le_mul_of_nonneg_right response_coeff upper_nonneg)
        (mul_le_mul_of_nonneg_right force_coeff force_nonneg)
    _ = _ := by ring

end Cartan.AngularCylinder
