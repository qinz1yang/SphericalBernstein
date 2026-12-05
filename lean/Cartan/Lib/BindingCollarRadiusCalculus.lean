import Cartan.Lib.FoldedBindingCollar

noncomputable section

namespace Cartan.BindingCollarRadiusCalculus

open FoldedBindingCollar

theorem radius_pos {param : ℝ} (positive : 0 < param) (logq : ℝ) :
    0 < radiusAt param logq := by
  unfold radiusAt
  positivity

theorem radius_lt_one {param : ℝ} (positive : 0 < param) (logq : ℝ) :
    radiusAt param logq < 1 := by
  unfold radiusAt
  apply (Real.sqrt_lt' zero_lt_one).mpr
  rw [one_pow, div_lt_one (by positivity)]
  linarith [Real.exp_pos (2 * logq)]

theorem radius_hasDerivAt {param : ℝ} (positive : 0 < param) (logq : ℝ) :
    HasDerivAt (radiusAt param) (-(radiusAt param logq) * (1 - radiusAt param logq ^ 2)) logq := by
  let denom := param + Real.exp (2 * logq)
  let radial := radiusAt param logq
  have denPos : 0 < denom := by dsimp [denom]; positivity
  have radPos : 0 < radial := radius_pos positive logq
  have radSq : radial ^ 2 = param / denom := Real.sq_sqrt (by positivity)
  have relation : radial ^ 2 * denom = param := (eq_div_iff denPos.ne').mp radSq
  have expDer : HasDerivAt (fun time : ℝ => Real.exp (2 * time)) (Real.exp (2 * logq) * 2) logq := by
    convert ((hasDerivAt_id logq).const_mul 2).exp using 1 <;> simp
  have denDer := expDer.const_add param
  have quotDer := (hasDerivAt_const logq param).div denDer denPos.ne'
  have rootDer := quotDer.sqrt (div_pos positive denPos).ne'
  apply rootDer.congr_deriv
  change (0 * denom - param * (Real.exp (2 * logq) * 2)) / denom ^ 2 / (2 * radial) =
    -radial * (1 - radial ^ 2)
  have expEq : Real.exp (2 * logq) = denom - param := by simp [denom]
  rw [expEq, ← relation]
  field_simp [denPos.ne', radPos.ne']
  ring

theorem abs_radius_rate_le {param : ℝ} (positive : 0 < param) (logq : ℝ) :
    |-(radiusAt param logq) * (1 - radiusAt param logq ^ 2)| ≤ radiusAt param logq := by
  have nonneg := (radius_pos positive logq).le
  have small := radius_lt_one positive logq
  rw [abs_mul, abs_neg, abs_of_nonneg nonneg, abs_of_nonneg (sub_nonneg.mpr (by nlinarith))]
  exact mul_le_of_le_one_right nonneg (by nlinarith [sq_nonneg (radiusAt param logq)])

end Cartan.BindingCollarRadiusCalculus
