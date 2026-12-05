import Cartan.Lib.FoldedEndpointRadialWeights
import Cartan.Lib.FoldedSharpContinuation

noncomputable section

open Real Set

namespace Cartan.FoldedLogMeridianWeights

def axis (param time : ℝ) := (timeRate param time)⁻¹

def radius (param time : ℝ) := √param * exp (-time) * axis param time

theorem rate_sq {param : ℝ} (hp : 0 < param) (time : ℝ) :
    timeRate param time ^ 2 = 1 + param * exp (-time) ^ 2 := by
  rw [timeRate, Real.sq_sqrt (by positivity), Real.exp_neg, inv_pow,
    ← Real.exp_nat_mul]
  simp [div_eq_mul_inv]

theorem rate_pos {param : ℝ} (hp : 0 < param) (time : ℝ) : 0 < timeRate param time := by
  unfold timeRate
  positivity

theorem axis_pos {param : ℝ} (hp : 0 < param) (time : ℝ) : 0 < axis param time :=
  inv_pos.mpr (rate_pos hp time)

theorem radius_pos {param : ℝ} (hp : 0 < param) (time : ℝ) : 0 < radius param time :=
  mul_pos (mul_pos (Real.sqrt_pos.mpr hp) (exp_pos _)) (axis_pos hp _)

theorem unit_weights {param : ℝ} (hp : 0 < param) (time : ℝ) :
    radius param time ^ 2 + axis param time ^ 2 = 1 := by
  simp only [radius, axis, mul_pow, inv_pow, Real.sq_sqrt hp.le]
  field_simp [(rate_pos hp time).ne']
  linarith [rate_sq hp time]

theorem axis_derivative {param : ℝ} (hp : 0 < param) (time : ℝ) :
    HasDerivAt (axis param) (axis param time * radius param time ^ 2) time := by
  have expD := ((hasDerivAt_id time).neg.exp.pow 2).const_mul param
  have pos : 0 < 1 + param * exp (-time) ^ 2 := by positivity
  have root : (fun value => √(1 + param * exp (-value) ^ 2)) = timeRate param := by
    funext value
    rw [← rate_sq hp, sqrt_sq (rate_pos hp _).le]
  have diff := ((expD.const_add 1).sqrt pos.ne').inv (sqrt_pos.mpr pos).ne'
  change HasDerivAt (fun value => (√(1 + param * exp (-value) ^ 2))⁻¹) _ time at diff
  rw [show (fun value => (√(1 + param * exp (-value) ^ 2))⁻¹) = axis param from
    congrArg (fun field : ℝ → ℝ => fun value => (field value)⁻¹) root] at diff
  refine diff.congr_deriv ?_
  simp only [Pi.pow_apply, Pi.neg_apply, id_eq]
  rw [show √(1 + param * exp (-time) ^ 2) = timeRate param time from congrFun root time]
  simp only [axis, radius, mul_pow, Real.sq_sqrt hp.le, axis]
  field_simp [(rate_pos hp time).ne']
  ring

theorem radius_derivative {param : ℝ} (hp : 0 < param) (time : ℝ) :
    HasDerivAt (radius param) (-radius param time * axis param time ^ 2) time := by
  have diff := (((hasDerivAt_id time).neg.exp).const_mul (√param)).mul (axis_derivative hp time)
  refine diff.congr_deriv ?_
  change √param * (exp (-time) * -1) * axis param time +
    (√param * exp (-time)) * (axis param time * radius param time ^ 2) = _
  linear_combination (norm := (unfold radius; ring)) (radius param time) * (unit_weights hp time)

theorem axis_strictMono {param : ℝ} (hp : 0 < param) : StrictMono (axis param) :=
  strictMono_of_deriv_pos fun time => (axis_derivative hp time).deriv ▸
    mul_pos (axis_pos hp time) (sq_pos_of_pos (radius_pos hp time))

theorem weight_factor {dim : ℕ} (hd : 1 < dim) (time : ℝ) :
    let param := SharpContinuation.parameter dim
    radius param time ^ 5 * axis param time ^ (dim - 1) =
      (√param) ^ 5 * timeWeight param time := by
  intro param
  have dimPos : (1 : ℝ) < dim := by exact_mod_cast hd
  have hp : 0 < param := div_pos (by norm_num) (sub_pos.mpr dimPos)
  have eqDim : 3 / param = (dim : ℝ) - 1 := by
    dsimp [param, SharpContinuation.parameter]; field_simp
  have hrs := rate_sq hp time
  have he : exp (-2 * time) = exp (-time) ^ 2 := by rw [← exp_nat_mul]; congr 1; push_cast; ring
  have expFive : exp (-5 * time) = exp (-time) ^ 5 := by rw [← exp_nat_mul]; congr 1; push_cast; ring
  have rate := rate_pos hp time
  have exponent : 2 * (-(5 + 3 / param) / 2) = -((5 + (dim - 1) : ℕ) : ℝ) := by
    rw [eqDim]; push_cast [Nat.one_le_of_lt hd]; ring
  simp only [timeWeight, ite_eq_right hp.ne', he, ← hrs, expFive]
  rw [← Real.rpow_natCast (timeRate param time) 2, ← Real.rpow_mul rate.le]
  norm_num only [Nat.cast_ofNat] at *
  rw [exponent, Real.rpow_neg rate.le, Real.rpow_natCast, pow_add]
  simp [radius, axis, mul_pow]; ring

end Cartan.FoldedLogMeridianWeights
