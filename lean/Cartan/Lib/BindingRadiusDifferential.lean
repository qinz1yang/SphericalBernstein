import Cartan.Lib.FoldedBindingCollar

noncomputable section

namespace Cartan.BindingRadiusDifferential

open FoldedBindingCollar

theorem radius_pos {param : ℝ} (positive : 0 < param) (logq : ℝ) : 0 < radiusAt param logq := by
  unfold radiusAt
  positivity

theorem radius_sq {param : ℝ} (positive : 0 < param) (logq : ℝ) :
    radiusAt param logq ^ 2 = param / (param + Real.exp (2 * logq)) :=
  Real.sq_sqrt (by positivity)

theorem time_inverse_sq {param : ℝ} (positive : 0 < param) (logq : ℝ) :
    (timeRate param logq)⁻¹ ^ 2 = 1 - radiusAt param logq ^ 2 := by
  rw [timeRate, inv_pow, Real.sq_sqrt (by positivity), radius_sq positive]
  have he := Real.exp_pos (2 * logq)
  field_simp
  <;> ring

theorem radial_deriv {param : ℝ} (positive : 0 < param) (logq : ℝ) :
    HasDerivAt (radiusAt param) (-radiusAt param logq * (1 - radiusAt param logq ^ 2)) logq := by
  have he := Real.exp_pos (2 * logq)
  have hden : 0 < param + Real.exp (2 * logq) := by positivity
  have h := (hasDerivAt_const logq param).div ((hasDerivAt_const logq param).add
    (((hasDerivAt_id logq).const_mul 2).exp)) hden.ne'
  have hd := h.sqrt (div_pos positive hden).ne'
  convert hd using 1
  · rfl
  change -radiusAt param logq * (1 - radiusAt param logq ^ 2) =
    (0 * (param + Real.exp (2 * logq)) - param * (0 + Real.exp (2 * logq) * (2 * 1))) /
      (param + Real.exp (2 * logq)) ^ 2 / (2 * radiusAt param logq)
  have hr := radius_pos positive logq
  have hs := radius_sq positive logq
  rw [hs]
  field_simp [hden.ne', hr.ne'] at hs ⊢
  nlinarith [congrArg (fun val => val * Real.exp (2 * logq)) hs]

end Cartan.BindingRadiusDifferential
