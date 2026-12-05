import Cartan.Lib.FoldedLogMeridianWeights
import Cartan.Lib.FoldedPhysicalParallelCoordinates

noncomputable section

open scoped ContDiff

namespace Cartan.SignedFocalAreaRadial

open FoldedLogMeridianWeights FoldedPhysicalParallelCoordinates

def speed (param radius : ℝ) := Real.sqrt (radius ^ 2 + param)

def compactRadius (radius : ℝ) := radius / speed 1 radius

def radialMass (param : ℝ) (order : ℕ) (radius : ℝ) := (speed param radius)⁻¹ ^ (order + 6)

theorem speed_pos {param : ℝ} (positive : 0 < param) (radius : ℝ) : 0 < speed param radius := by
  unfold speed
  positivity

theorem speed_smooth {param : ℝ} (positive : 0 < param) : ContDiff ℝ ∞ (speed param) := by
  unfold speed
  fun_prop (disch := intros; positivity)

theorem compactRadius_smooth : ContDiff ℝ ∞ compactRadius :=
  contDiff_id.div (speed_smooth zero_lt_one) (fun radius => (speed_pos zero_lt_one radius).ne')

theorem compactRadius_bound (radius : ℝ) : compactRadius radius ^ 2 < 1 := by
  rw [compactRadius, div_pow, speed, Real.sq_sqrt (by positivity), div_lt_one (by positivity)]
  linarith

theorem compactRadius_exp (time : ℝ) : compactRadius (Real.exp time) = timeAxis time := by
  unfold compactRadius timeAxis FoldedSquareInverse.logSquare FoldedSlice.targetLevel speed
  rw [two_mul, Real.exp_add, ← sq, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le, add_comm]

theorem rate_at_log {param radius : ℝ} (positive : 0 < param) (inside : 0 < radius) :
    timeRate param (Real.log radius) = speed param radius / radius := by
  rw [timeRate, two_mul, Real.exp_add, Real.exp_log inside, ← sq,
    show 1 + param / radius ^ 2 = (radius ^ 2 + param) / radius ^ 2 by field_simp,
    Real.sqrt_div (by positivity), Real.sqrt_sq inside.le, speed]

theorem parameter_pos {dim : ℕ} (large : 1 < dim) : 0 < SharpContinuation.parameter dim :=
  div_pos (by norm_num) (sub_pos.mpr (by exact_mod_cast large))

theorem weight_at_log {dim : ℕ} (large : 1 < dim) {radius : ℝ} (inside : 0 < radius) :
    let param := SharpContinuation.parameter dim
    timeWeight param (Real.log radius) / timeRate param (Real.log radius) =
      radius * radius ^ (dim - 1) * radialMass param (dim - 1) radius := by
  intro param
  have positive : 0 < param := parameter_pos large
  have root := (Real.sqrt_pos.mpr positive).ne'
  have nonzero := (speed_pos positive radius).ne'
  have axis_eq : axis param (Real.log radius) = radius / speed param radius := by
    rw [axis, rate_at_log positive inside, inv_div]
  have radius_eq : FoldedLogMeridianWeights.radius param (Real.log radius) = √param / speed param radius := by
    rw [FoldedLogMeridianWeights.radius, Real.exp_neg, Real.exp_log inside, axis_eq]
    field_simp
  have fact := weight_factor large (Real.log radius)
  change FoldedLogMeridianWeights.radius param _ ^ 5 * axis param _ ^ (dim - 1) =
    √param ^ 5 * timeWeight param _ at fact
  rw [radius_eq, axis_eq, div_pow, div_pow] at fact
  have eqWeight : timeWeight param (Real.log radius) = radius ^ (dim - 1) /
      (speed param radius ^ 5 * speed param radius ^ (dim - 1)) := by
    apply (mul_left_cancel₀ (pow_ne_zero 5 root))
    rw [← fact]
    ring
  rw [eqWeight, rate_at_log positive inside, radialMass, pow_add, inv_pow, inv_pow]
  field_simp

end Cartan.SignedFocalAreaRadial
