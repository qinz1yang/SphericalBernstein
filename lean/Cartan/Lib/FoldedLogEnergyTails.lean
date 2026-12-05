import Cartan.Lib.CylinderTailWeight

noncomputable section

open Set MeasureTheory

namespace Cartan.FoldedLogEnergyTails

theorem integrable_weighted_exp {param rate : ℝ} (positive : 0 < param)
    (leftDecay : 0 < rate + 3 / param) (rightDecay : rate < 5) :
    Integrable (fun time => Real.exp (rate * time) * timeWeight param time) := by
  let power := -(5 + 3 / param) / 2
  have exponent : power ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num)
  have continuous : Continuous (fun time => Real.exp (rate * time) * timeWeight param time) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (CylinderTailWeight.weight_continuous positive.le)
  have nonnegative (time : ℝ) := mul_nonneg (Real.exp_pos (rate * time)).le
    (CylinderTailWeight.weight_pos positive.le time).le
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  constructor
  · have major := (integrableOn_exp_mul_Iic leftDecay 0).const_mul (param ^ power)
    apply major.mono' continuous.aestronglyMeasurable
    filter_upwards with time
    rw [Real.norm_eq_abs, abs_of_nonneg (nonnegative time)]
    have core := Real.rpow_le_rpow_of_nonpos (mul_pos positive (Real.exp_pos (-2 * time)))
      (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1)) exponent
    simp only [timeWeight, ite_eq_right_iff.mpr (fun impossible => (positive.ne' impossible).elim)]
    change Real.exp (rate * time) * (Real.exp (-5 * time) * (1 + param * Real.exp (-2 * time)) ^ power) ≤ _
    calc
      _ ≤ Real.exp (rate * time) * (Real.exp (-5 * time) * (param * Real.exp (-2 * time)) ^ power) := by
        gcongr
      _ = param ^ power * Real.exp ((rate + 3 / param) * time) := by
        rw [Real.mul_rpow positive.le (Real.exp_pos _).le, ← Real.exp_mul]
        calc
          _ = param ^ power * (Real.exp (rate * time) * Real.exp (-5 * time) * Real.exp (-2 * time * power)) := by ring
          _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 2; dsimp [power]; ring
  · have major := integrableOn_exp_mul_Ioi (sub_neg.mpr rightDecay) 0
    apply major.mono' continuous.aestronglyMeasurable
    filter_upwards with time
    rw [Real.norm_eq_abs, abs_of_nonneg (nonnegative time)]
    have core := Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right
      (mul_nonneg positive.le (Real.exp_pos (-2 * time)).le) : 1 ≤ 1 + param * Real.exp (-2 * time)) exponent
    simp only [timeWeight, ite_eq_right_iff.mpr (fun impossible => (positive.ne' impossible).elim)]
    change Real.exp (rate * time) * (Real.exp (-5 * time) * (1 + param * Real.exp (-2 * time)) ^ power) ≤ _
    calc
      _ ≤ Real.exp (rate * time) * (Real.exp (-5 * time) * 1) := by gcongr
      _ = _ := by rw [mul_one, ← Real.exp_add]; congr 1; ring

theorem integrable_weight {param : ℝ} (positive : 0 < param) : Integrable (timeWeight param) := by
  simpa using integrable_weighted_exp (rate := 0) positive (by positivity) (by norm_num)

end Cartan.FoldedLogEnergyTails
