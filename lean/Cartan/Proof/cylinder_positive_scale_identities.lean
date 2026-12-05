import Cartan.Spec.cylinder_positive_scale_identities

namespace Cartan.Proof

open Cartan.Cylinder Real Set

private theorem drift_strict_anti {dim : ℕ} (hdim : 2 ≤ dim) :
    StrictAntiOn (drift dim) (Ioi 0) := by
  intro earlier hearlier later _ hlt
  have hdiff := sinh_pos_iff.mpr (sub_pos.mpr hlt)
  rw [sinh_sub] at hdiff
  have htanh : tanh earlier < tanh later := by
    rw [tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh,
      div_lt_div_iff₀ (cosh_pos _) (cosh_pos _)]
    linarith
  have hpos : 0 < tanh earlier := by
    rw [tanh_eq_sinh_div_cosh]
    exact div_pos (sinh_pos_iff.mpr hearlier) (cosh_pos _)
  have hreal : (2 : ℝ) ≤ dim := by exact_mod_cast hdim
  exact sub_lt_sub (div_lt_div_of_pos_left (by linarith : 0 < (dim : ℝ) - 1) hpos htanh)
    (mul_lt_mul_of_pos_left htanh (by positivity : 0 < (dim : ℝ) + 4))

private theorem deriv_power_factored {func : ℝ → ℝ} {time rate : ℝ}
    (hderiv : HasDerivAt func rate time) (hnonzero : func time ≠ 0) (power : ℕ) :
    HasDerivAt (fun value => func value ^ power)
      (func time ^ power * (power * rate / func time)) time := by
  apply (hderiv.pow power).congr_deriv
  cases power with
  | zero => simp
  | succ power =>
    simp only [Nat.succ_sub_one, pow_succ]
    field_simp [hnonzero] <;> ring

private theorem weight_has_deriv {dim : ℕ} (hdim : 2 ≤ dim) {time : ℝ} (htime : 0 < time) :
    HasDerivAt (weight dim) (weight dim time * drift dim time) time := by
  have hsinh := (sinh_pos_iff.mpr htime).ne'
  have hcosh := (cosh_pos time).ne'
  have hnum := deriv_power_factored (hasDerivAt_sinh time) hsinh (dim - 1)
  have hden := deriv_power_factored (hasDerivAt_cosh time) hcosh (dim + 4)
  apply (hnum.div hden (pow_ne_zero _ hcosh)).congr_deriv
  simp only [weight, drift, Nat.cast_sub (by omega : 1 ≤ dim), Nat.cast_one, Nat.cast_add,
    Nat.cast_ofNat, tanh_eq_sinh_div_cosh]
  field_simp [hsinh, hcosh] <;> ring

private theorem radius_speed {scale : ℝ} (hscale : 0 < scale) (time : ℝ) :
    sqrt (scale + (sqrt scale * sinh time) ^ 2) = sqrt scale * cosh time := by
  apply (sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2
  rw [mul_pow, mul_pow, sq_sqrt hscale.le, cosh_sq]
  ring

private theorem physical_time {scale : ℝ} (hscale : 0 < scale) (time : ℝ) :
    shiftedTime scale (sqrt scale * sinh time) = time - log (2 / sqrt scale) := by
  have hroot := (sqrt_pos.2 hscale).ne'
  rw [shiftedTime, add_comm ((sqrt scale * sinh time) ^ 2), radius_speed hscale,
    ← mul_add, sinh_add_cosh, log_div (mul_ne_zero hroot (exp_pos _).ne') (by norm_num),
    log_mul hroot (exp_pos _).ne', log_exp, log_div (by norm_num) hroot]
  ring

private theorem physical_drift {dim : ℕ} {scale time : ℝ} (hscale : 0 < scale)
    (hproduct : scale * ((dim : ℝ) - 1) = 3) (htime : 0 < time) :
    scaledDrift scale (sqrt scale * sinh time) = drift dim time := by
  have hsinh := (sinh_pos_iff.mpr htime).ne'
  have hcosh := (cosh_pos time).ne'
  have hnum : ((dim : ℝ) - 1) * cosh time ^ 2 - (dim + 4 : ℝ) * sinh time ^ 2 =
      (dim : ℝ) - 1 - 5 * sinh time ^ 2 := by rw [cosh_sq]; ring
  have hdrift : drift dim time = ((dim : ℝ) - 1 - 5 * sinh time ^ 2) /
      (sinh time * cosh time) := by
    rw [drift, tanh_eq_sinh_div_cosh, ← hnum]
    field_simp [hsinh, hcosh] <;> ring
  have hden : sqrt scale * sinh time * (sqrt scale * cosh time) =
      scale * (sinh time * cosh time) := by
    calc
      _ = sqrt scale ^ 2 * (sinh time * cosh time) := by ring
      _ = _ := by rw [sq_sqrt hscale.le]
  rw [hdrift, scaledDrift, radius_speed hscale, hden, mul_pow, sq_sqrt hscale.le, ← hproduct]
  field_simp [hscale.ne', hsinh, hcosh] <;> ring

private theorem physical_weight {dim : ℕ} (hdim : 2 ≤ dim) {scale time : ℝ}
    (hscale : 0 < scale) (hexponent : 5 + 3 / scale = ((dim + 4 : ℕ) : ℝ))
    (htime : 0 < time) :
    scaledWeight scale (sqrt scale * sinh time) = weight dim time / scale ^ (5 / 2 : ℝ) := by
  have hsinh := sinh_pos_iff.mpr htime
  have hcosh := cosh_pos time
  have hratio := div_pos hcosh hsinh
  have hbase : 1 + scale / (sqrt scale * sinh time) ^ 2 = (cosh time / sinh time) ^ 2 := by
    rw [mul_pow, sq_sqrt hscale.le, div_pow, cosh_sq]
    field_simp [hsinh.ne', hscale.ne'] <;> ring
  have hpow : sinh time ^ (dim + 4) = sinh time ^ (dim - 1) * sinh time ^ 5 := by
    rw [← pow_add, show dim - 1 + 5 = dim + 4 by omega]
  rw [scaledWeight, if_neg hscale.ne', hbase, rpow_div_two_eq_sqrt _ (sq_nonneg _),
    sqrt_sq hratio.le, hexponent, rpow_neg hratio.le, rpow_natCast, div_pow, hpow,
    weight, rpow_div_two_eq_sqrt _ hscale.le, rpow_ofNat]
  field_simp [hsinh.ne', hcosh.ne', (sqrt_pos.2 hscale).ne'] <;> ring

theorem cylinder_positive_scale_identities : Cartan.Spec.cylinder_positive_scale_identities := by
  intro dim hdim
  let scale : ℝ := 3 / ((dim : ℝ) - 1)
  have hreal : (2 : ℝ) ≤ dim := by exact_mod_cast hdim
  have hdiff : 0 < (dim : ℝ) - 1 := by linarith
  have hscale : 0 < scale := div_pos (by norm_num) hdiff
  have hproduct : scale * ((dim : ℝ) - 1) = 3 := div_mul_cancel₀ _ hdiff.ne'
  have hexponent : 5 + 3 / scale = ((dim + 4 : ℕ) : ℝ) := by
    rw [← hproduct, mul_div_cancel_left₀ _ hscale.ne']
    push_cast
    ring
  change ScalingLaws dim scale
  refine ⟨drift_strict_anti hdim, ?_⟩
  intro time htime
  refine ⟨weight_has_deriv hdim htime, ?_, physical_time hscale time,
    physical_drift hscale hproduct htime, physical_weight hdim hscale hexponent htime⟩
  rw [radius_speed hscale]
  exact (hasDerivAt_sinh time).const_mul (sqrt scale)

end Cartan.Proof
