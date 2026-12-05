import Cartan.Lib.FoldedSharpContinuation
import Cartan.Lib.ShortMeridianFrame

noncomputable section

open Set
open scoped InnerProductSpace

namespace Cartan.FoldedAxialRadiusSlope

open Folded SharpContinuation

theorem physical_rate_lower {param radius : ℝ} (hp : 0 < param) (hr : 0 < radius) :
    √param ≤ timeRate param (Real.log radius) * radius := by
  have power : Real.exp (2 * Real.log radius) = radius ^ 2 := by
    rw [two_mul, Real.exp_add, Real.exp_log hr, pow_two]
  rw [timeRate, power]
  have pos : 0 < 1 + param / radius ^ 2 := by positivity
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hr.le)).mp
  rw [Real.sq_sqrt hp.le, mul_pow, Real.sq_sqrt pos.le, add_mul, one_mul,
    div_mul_cancel₀ _ (pow_ne_zero 2 hr.ne')]
  linarith [sq_nonneg radius]

theorem partial_bounds {sectionMap : Field (Vec 4)} {height : Field ℝ} {param radius label bound : ℝ}
    (hp : 0 < param) (hr : 0 < radius) (hl : label ∈ Ioo (0 : ℝ) (Real.pi / 6))
    (jet : ClosedJet param sectionMap height)
    (radial : ‖derivAxis 0 (sectionSlice sectionMap) (Real.log radius) label‖ ≤ radius * bound)
    (angular : ‖derivAxis 1 (sectionSlice sectionMap) (Real.log radius) label‖ ≤ bound)
    (regular : 0 < ‖derivAxis 1 (sectionSlice sectionMap) (Real.log radius) label‖) :
    |derivAxis 0 height (Real.log radius) label / radius| ≤ 1 / √param + 2 * bound ∧
      |derivAxis 1 height (Real.log radius) label| ≤ bound := by
  let time := Real.log radius
  let points := sectionSlice sectionMap
  let rate := timeRate param time
  let along := derivAxis 1 points time label
  let velocity := rate • derivAxis 0 points time label
  let normal := sliceNormal points time label
  let speed : ℝ := ⟪velocity, normal⟫_ℝ
  let drift : ℝ := ⟪velocity, along⟫_ℝ / ‖along‖ ^ 2
  let radialJet := derivAxis 0 height time label
  let angularJet := derivAxis 1 height time label
  change 0 < ‖along‖ at regular
  have ratePos : 0 < rate := by dsimp only [rate, timeRate]; positivity
  have gate := (Real.sqrt_le_iff.mp (jet.2 time label hl)).2
  change (rate * radialJet - drift * angularJet) ^ 2 / (1 + speed ^ 2) + angularJet ^ 2 / ‖along‖ ^ 2 ≤ _ at gate
  have budget : (rate * radialJet - drift * angularJet) ^ 2 / (1 + speed ^ 2) + angularJet ^ 2 / ‖along‖ ^ 2 ≤ 1 :=
    gate.trans (by norm_num)
  have angleSq : angularJet ^ 2 ≤ ‖along‖ ^ 2 := (div_le_one (sq_pos_of_pos regular)).mp
    ((le_add_of_nonneg_left (by positivity)).trans budget)
  have angleBound := abs_le_of_sq_le_sq angleSq regular.le
  have residualSq : (rate * radialJet - drift * angularJet) ^ 2 ≤ 1 + speed ^ 2 :=
    (div_le_one (by positivity)).mp ((le_add_of_nonneg_right (by positivity)).trans budget)
  have residual : |rate * radialJet - drift * angularJet| ≤ 1 + |speed| := by
    apply abs_le_of_sq_le_sq _ (by positivity)
    nlinarith only [residualSq, sq_abs speed, abs_nonneg speed]
  have unit : ‖normal‖ ≤ 1 := ShortMeridianFrame.direction_norm_le _
  have speedBound : |speed| ≤ ‖velocity‖ := (abs_real_inner_le_norm velocity normal).trans
    ((mul_le_mul_of_nonneg_left unit (norm_nonneg _)).trans_eq (mul_one _))
  have driftBound : |drift * angularJet| ≤ ‖velocity‖ := calc
    _ = |drift| * |angularJet| := abs_mul ..
    _ ≤ |drift| * ‖along‖ := mul_le_mul_of_nonneg_left angleBound (abs_nonneg _)
    _ = |⟪velocity, along⟫_ℝ| / ‖along‖ := by
      dsimp only [drift]
      rw [abs_div, abs_of_pos (sq_pos_of_pos regular)]
      field_simp [regular.ne']
    _ ≤ ‖velocity‖ := (div_le_iff₀ regular).mpr (abs_real_inner_le_norm ..)
  have timeBound : |rate * radialJet| ≤ 1 + 2 * ‖velocity‖ := calc
    _ ≤ |rate * radialJet - drift * angularJet| + |drift * angularJet| := by
      simpa only [sub_add_cancel] using abs_add_le (rate * radialJet - drift * angularJet) (drift * angularJet)
    _ ≤ _ := by linarith only [residual, driftBound, speedBound]
  have velocityBound : ‖velocity‖ ≤ rate * (radius * bound) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ratePos]
    exact mul_le_mul_of_nonneg_left radial ratePos.le
  have oneBound : 1 ≤ rate * radius * (1 / √param) := by
    rw [mul_one_div, le_div_iff₀ (Real.sqrt_pos.mpr hp), one_mul]
    exact physical_rate_lower hp hr
  refine ⟨?_, angleBound.trans angular⟩
  change |radialJet / radius| ≤ _
  rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]
  apply le_of_mul_le_mul_left (a := rate) _ ratePos
  rw [abs_mul, abs_of_pos ratePos] at timeBound
  nlinarith only [timeBound, velocityBound, oneBound]

end Cartan.FoldedAxialRadiusSlope
