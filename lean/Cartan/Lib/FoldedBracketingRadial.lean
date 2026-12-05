import Cartan.Lib.RadialStripTimeBuffer
import Cartan.Lib.CylinderTailWeight

noncomputable section

open Set Real MeasureTheory

namespace Cartan.FoldedBracketingRadial

open AngularCylinder MovingWindowForms CylinderTailWeight

theorem mass_integrable {param : ℝ} (positive : 0 < param) (small : param ≤ 1) :
    Integrable (radialMass param) := by
  have meas := (mass_continuous positive.le).aestronglyMeasurable (μ := volume)
  have top (time : ℝ) : radialMass param time ≤ timeWeight param time :=
    div_le_self (weight_pos positive.le time).le (rate_ge_one positive.le time)
  let power := -(5 + 3 / param) / 2
  have exponent : power ≤ -3 := by
    have hp : 1 ≤ 3 / param := (le_div_iff₀ positive).2 (by linarith)
    dsimp [power]; linarith
  have bound (time : ℝ) : timeWeight param time ≤ exp (-5 * time) := by
    simp only [timeWeight, ite_eq_right positive.ne']
    exact mul_le_of_le_one_right (exp_pos _).le (rpow_le_one_of_one_le_of_nonpos
      (by have := mul_pos positive (exp_pos (-2 * time)); linarith) (by linarith only [exponent] : power ≤ 0))
  have left (time : ℝ) : timeWeight param time ≤ param⁻¹ ^ 3 * exp time := by
    let base := 1 + param * exp (-2 * time)
    have hb : 1 ≤ base := le_add_of_nonneg_right (mul_pos positive (exp_pos _)).le
    have hbase : 0 < param * exp (-2 * time) := mul_pos positive (exp_pos _)
    change exp (-5 * time) * (if param = 0 then _ else base ^ power) ≤ _
    rw [ite_eq_right positive.ne']
    calc
      _ ≤ exp (-5 * time) * base ^ (-(3 : ℝ)) := by gcongr
      _ ≤ exp (-5 * time) * (param * exp (-2 * time)) ^ (-(3 : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
        exact rpow_le_rpow_of_nonpos hbase (by dsimp [base]; linarith) (by norm_num)
      _ = _ := by
        rw [rpow_neg hbase.le, show (3 : ℝ) = (3 : ℕ) by norm_num, rpow_natCast, mul_pow,
          ← exp_nat_mul, mul_inv, ← exp_neg]
        rw [mul_left_comm, ← exp_add]
        norm_num; ring_nf <;> simp
  have neg : IntegrableOn (radialMass param) (Iic 0) := by
    apply ((integrableOn_exp_Iic 0).const_mul (param⁻¹ ^ 3)).mono' meas.restrict
    exact Filter.Eventually.of_forall fun time => by simpa only [Real.norm_of_nonneg (mass_nonneg positive.le time)] using (top time).trans (left time)
  have pos : IntegrableOn (radialMass param) (Ioi 0) := by
    apply (integrableOn_exp_mul_Ioi (by norm_num : (-5 : ℝ) < 0) 0).mono' meas.restrict
    exact Filter.Eventually.of_forall fun time => by simpa only [Real.norm_of_nonneg (mass_nonneg positive.le time)] using (top time).trans (bound time)
  simpa using neg.union pos

def toTime (param logq : ℝ) := stripTime param (exp logq)

def toLog (param time : ℝ) := log (radialVariable param time)

theorem radius_time {param : ℝ} (hp : 0 < param) (logq : ℝ) :
    radialVariable param (toTime param logq) = exp logq := by
  simp [radialVariable, toTime, stripTime, hp.ne']; field_simp

theorem log_time {param : ℝ} (hp : 0 < param) (logq : ℝ) : toLog param (toTime param logq) = logq := by
  simp [toLog, radius_time hp]

theorem time_log {param time : ℝ} (hp : 0 < param) (positive : 0 < radialVariable param time) :
    toTime param (toLog param time) = time := by
  unfold toTime toLog
  rw [exp_log positive]
  simp [stripTime, radialVariable, hp.ne', mul_div_cancel_left₀ _ (sqrt_pos.mpr hp).ne']

theorem strip_derivative {param : ℝ} (hp : 0 < param) (logq : ℝ) :
    HasDerivAt (toTime param) (timeRate param logq)⁻¹ logq := by
  have eqn : timeRate param logq = √(exp logq ^ 2 + param) / exp logq := by
    unfold timeRate
    rw [show 2 * logq = logq + logq by ring, exp_add, ← sq,
      show 1 + param / exp logq ^ 2 = (exp logq ^ 2 + param) / exp logq ^ 2 by field_simp]
    rw [sqrt_div (by positivity), sqrt_sq (exp_pos _).le]
  convert (hasDerivAt_stripTime hp.le (exp_pos logq)).comp logq (hasDerivAt_exp logq) using 1
  · rfl
  · rw [eqn]; simp [div_eq_mul_inv, mul_comm]

theorem weight_time {param : ℝ} (hp : 0 < param) (logq : ℝ) :
    radialWeight param (toTime param logq) = timeWeight param logq := by
  simp only [radialWeight, radius_time hp, timeWeight, ite_eq_right hp.ne']
  have powers (count : ℕ) : exp (-(count : ℝ) * logq) = (exp logq ^ count)⁻¹ := by
    rw [neg_mul, exp_neg, exp_nat_mul]
  simp only [show exp (-5 * logq) = _ from powers 5, show exp (-2 * logq) = _ from powers 2,
    div_eq_mul_inv, one_mul]
  rfl

theorem integral_buffer {param : ℝ} (hp : 0 < param) (field : ℝ → ℝ) :
    (∫ time in timeStrip param (1 / 3) 12, field time) =
      ∫ logq in Icc (log (1 / 3)) (log 12), (timeRate param logq)⁻¹ * field (toTime param logq) := by
  let domain := Icc (log (1 / 3)) (log 12)
  have image : toTime param '' domain = timeStrip param (1 / 3) 12 := by
    ext time
    constructor
    · rintro ⟨logq, ⟨lower, upper⟩, rfl⟩
      change radialVariable param (toTime param logq) ∈ Icc _ _
      rw [radius_time hp]
      exact ⟨(log_le_iff_le_exp (by norm_num)).mp lower, (le_log_iff_exp_le (by norm_num)).mp upper⟩
    · intro ht
      have lo := ht.1
      have hi := ht.2
      have hpos : 0 < radialVariable param time := lt_of_lt_of_le (by norm_num) lo
      exact ⟨toLog param time, ⟨log_le_log (by norm_num) lo, log_le_log hpos hi⟩, time_log hp hpos⟩
  rw [← image, integral_image_eq_integral_abs_deriv_smul (f' := fun logq => (timeRate param logq)⁻¹)
    measurableSet_Icc (fun logq _ => (strip_derivative hp logq).hasDerivWithinAt)
    (fun left _ right _ same => by simpa only [log_time hp] using congrArg (toLog param) same)]
  apply setIntegral_congr_fun measurableSet_Icc
  intro logq _
  dsimp only
  rw [abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans (rate_ge_one hp.le logq))), smul_eq_mul]

end Cartan.FoldedBracketingRadial
