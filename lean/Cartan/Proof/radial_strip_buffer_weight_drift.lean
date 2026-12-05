import Cartan.Spec.radial_strip_buffer_weight_drift
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.Complex.ExponentialBounds

open Set Real Cartan.AngularCylinder

noncomputable section

namespace Cartan.Proof

private def radialTime (param radial : ℝ) : ℝ :=
  if param = 0 then log radial else arsinh (radial / √param)

private theorem radial_time_eq {param radial : ℝ} (hp : 0 ≤ param) (hr : 0 < radial) :
    radialVariable param (radialTime param radial) = radial := by
  by_cases hz : param = 0
  · simp [radialVariable, radialTime, hz, exp_log hr]
  · simp [radialVariable, radialTime, hz, sinh_arsinh,
      (sqrt_pos.2 (lt_of_le_of_ne hp (Ne.symm hz))).ne', mul_div_cancel₀]

private theorem radial_mono {param : ℝ} (hp : 0 ≤ param) : StrictMono (radialVariable param) := by
  by_cases hz : param = 0
  · intro left right hlt
    simpa [radialVariable, hz] using exp_strictMono hlt
  · intro left right hlt
    simpa [radialVariable, hz] using
      mul_lt_mul_of_pos_left (sinh_lt_sinh.2 hlt) (sqrt_pos.2 (lt_of_le_of_ne hp (Ne.symm hz)))

private theorem strip_eq {param low high : ℝ} (hp : 0 ≤ param)
    (hl : 0 < low) (hh : 0 < high) :
    timeStrip param low high = Icc (radialTime param low) (radialTime param high) := by
  ext time
  change (low ≤ radialVariable param time ∧ radialVariable param time ≤ high) ↔ _
  nth_rw 1 [← radial_time_eq hp hl]
  nth_rw 1 [← radial_time_eq hp hh]
  exact and_congr (radial_mono hp).le_iff_le (radial_mono hp).le_iff_le

private theorem radial_deriv {param : ℝ} (hp : 0 ≤ param) (time : ℝ) :
    HasDerivAt (radialVariable param) (√(radialVariable param time ^ 2 + param)) time := by
  by_cases hz : param = 0
  · have heq : radialVariable param = exp := funext fun value => by simp [radialVariable, hz]
    rw [heq, hz, add_zero, sqrt_sq (exp_pos time).le]
    exact hasDerivAt_exp time
  · have hs : (√param * cosh time) ^ 2 = (√param * sinh time) ^ 2 + param := by
      rw [mul_pow, mul_pow, sq_sqrt hp, cosh_sq']
      ring
    have heq : radialVariable param = fun value => √param * sinh value :=
      funext fun value => by simp [radialVariable, hz]
    simpa [heq, ← hs, sqrt_sq (mul_nonneg (sqrt_nonneg _) (cosh_pos _).le)]
      using (hasDerivAt_sinh time).const_mul (√param)

private theorem radial_gap {param low high bound : ℝ} (hp : 0 ≤ param)
    (hl : 0 < low) (hlh : low ≤ high) (hb : √(high ^ 2 + param) ≤ bound) :
    high - low ≤ bound * (radialTime param high - radialTime param low) := by
  have hh := hl.trans_le hlh
  have hleft := radial_time_eq hp hl
  have hright := radial_time_eq hp hh
  have hord : radialTime param low ≤ radialTime param high :=
    (radial_mono hp).le_iff_le.mp (by simpa only [hleft, hright] using hlh)
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (a := radialTime param low) (b := radialTime param high)
    (fun time _ => (radial_deriv hp time).hasDerivWithinAt)
    (C := bound) (fun time ht => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _)]
      have hlow := (radial_mono hp).monotone ht.1
      have hhigh := (radial_mono hp).monotone ht.2.le
      rw [hleft] at hlow
      rw [hright] at hhigh
      have hsq : radialVariable param time ^ 2 ≤ high ^ 2 := by
        gcongr
        exact hl.le.trans hlow
      exact (sqrt_le_sqrt (add_le_add hsq (le_refl param))).trans hb)
    (radialTime param high) ⟨hord, le_rfl⟩
  simpa only [hleft, hright, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hlh)] using h

private theorem drift_bound {param time : ℝ} (hp : 0 ≤ param)
    (ht : time ∈ timeStrip param (1 / 3) 12) : |radialDrift param time| ≤ 22 := by
  let radial := radialVariable param time
  have hlo : 1 / 3 ≤ radial := ht.1
  have hr : 0 < radial := by linarith
  have hs : radial ≤ √(radial ^ 2 + param) := by
    calc
      radial = √(radial ^ 2) := (sqrt_sq hr.le).symm
      _ ≤ _ := sqrt_le_sqrt (le_add_of_nonneg_right hp)
  have hden : 0 < radial * √(radial ^ 2 + param) := mul_pos hr (hr.trans_le hs)
  have hsq : (1 / 3 : ℝ) ^ 2 ≤ radial ^ 2 := by gcongr
  have hprod : radial ^ 2 ≤ radial * √(radial ^ 2 + param) := by
    simpa only [pow_two] using mul_le_mul_of_nonneg_left hs hr.le
  change |(3 - 5 * radial ^ 2) / (radial * √(radial ^ 2 + param))| ≤ 22
  rw [abs_div, abs_of_pos hden, div_le_iff₀ hden, abs_le]
  constructor <;> linarith

private def weightLog (param radial : ℝ) : ℝ :=
  -5 * log radial + (if param = 0 then -3 / (2 * radial ^ 2)
    else log (1 + param / radial ^ 2) * (-(5 + 3 / param) / 2))

private theorem weight_eq_exp {param time : ℝ} (hp : 0 ≤ param)
    (hr : 0 < radialVariable param time) :
    radialWeight param time = exp (weightLog param (radialVariable param time)) := by
  have hbase : 0 < 1 + param / radialVariable param time ^ 2 := by positivity
  have hpow : exp (-5 * log (radialVariable param time)) =
      1 / radialVariable param time ^ 5 := by
    rw [show (-5 : ℝ) * log (radialVariable param time) =
      -((5 : ℕ) * log (radialVariable param time)) by push_cast; ring,
      exp_neg, exp_nat_mul, exp_log hr, one_div]
  rw [radialWeight, weightLog, exp_add, hpow]
  by_cases hz : param = 0
  · rw [ite_eq_left hz, ite_eq_left hz]
  · rw [ite_eq_right hz, ite_eq_right hz]
    congr 1
    exact rpow_def_of_pos hbase _

private theorem weight_log_deriv {param radial : ℝ} (hp : 0 ≤ param) (hr : 0 < radial) :
    HasDerivAt (weightLog param) ((3 - 5 * radial ^ 2) / (radial * (radial ^ 2 + param))) radial := by
  have hi := hasDerivAt_id radial
  have hsq := hi.pow 2
  have hlog := (hasDerivAt_log hr.ne').const_mul (-5)
  have hsum : 0 < radial ^ 2 + param := by positivity
  have hbase : 0 < 1 + param / radial ^ 2 := by positivity
  by_cases hz : param = 0
  · have hden : 2 * id radial ^ 2 ≠ 0 := by simpa only [id_eq] using
      (show 2 * radial ^ 2 ≠ 0 by positivity)
    have h := hlog.add ((hasDerivAt_const radial (-3 : ℝ)).div (hsq.const_mul 2) hden)
    convert h using 1
    · ext value
      simp [weightLog, hz, id]
    · simp [hz, id]
      field_simp
      ring
  · have hinner := (hasDerivAt_const radial (1 : ℝ)).add
      ((hasDerivAt_const radial param).div hsq (pow_ne_zero _ hr.ne'))
    have h := hlog.add ((hinner.log hbase.ne').mul_const (-(5 + 3 / param) / 2))
    convert h using 1
    · ext value
      simp [weightLog, hz, id]
    · simp [id]
      have hbase' : 1 + param / radial ^ 2 ≠ 0 := hbase.ne'
      field_simp [hz, hr.ne', hsum.ne', hbase']
      ring

private theorem weight_min {param radial : ℝ} (hp : 0 ≤ param)
    (hl : 1 / 3 ≤ radial) (hh : radial ≤ 12) :
    min (weightLog param (1 / 3)) (weightLog param 12) ≤ weightLog param radial := by
  let pivot := √(3 / 5 : ℝ)
  have hps : pivot ^ 2 = 3 / 5 := sq_sqrt (by norm_num)
  have hpn : 0 ≤ pivot := sqrt_nonneg _
  by_cases h : radial ≤ pivot
  · have hm : MonotoneOn (weightLog param) (Icc (1 / 3) pivot) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
      · exact fun value hv => (weight_log_deriv hp (by linarith [hv.1])).continuousAt.continuousWithinAt
      · intro value hv
        rw [interior_Icc] at hv
        exact (weight_log_deriv hp (by linarith [hv.1])).differentiableAt.differentiableWithinAt
      · intro value hv
        rw [interior_Icc] at hv
        have hvp : 0 < value := by linarith [hv.1]
        have hvs : value ^ 2 ≤ pivot ^ 2 := by gcongr; exact hv.2.le
        rw [(weight_log_deriv hp hvp).deriv]
        exact div_nonneg (by linarith) (by positivity)
    exact (min_le_left ..).trans (hm ⟨le_rfl, hl.trans h⟩ ⟨hl, h⟩ hl)
  · have hlo := le_of_not_ge h
    have hm : AntitoneOn (weightLog param) (Icc pivot 12) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc ..)
      · exact fun value hv => (weight_log_deriv hp (lt_of_lt_of_le
          (sqrt_pos.2 (by norm_num : (0 : ℝ) < 3 / 5)) hv.1)).continuousAt.continuousWithinAt
      · intro value hv
        rw [interior_Icc] at hv
        exact (weight_log_deriv hp (lt_of_le_of_lt hpn hv.1)).differentiableAt.differentiableWithinAt
      · intro value hv
        rw [interior_Icc] at hv
        have hvp : 0 < value := lt_of_le_of_lt hpn hv.1
        have hvs : pivot ^ 2 ≤ value ^ 2 := by gcongr; exact hv.1.le
        rw [(weight_log_deriv hp hvp).deriv]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    exact (min_le_right ..).trans (hm ⟨hlo, hh⟩ ⟨hlo.trans hh, le_rfl⟩ hh)

private theorem small_log_bound {param : ℝ} (hp : param ∈ Icc (0 : ℝ) 1) :
    log (1 + 9 * param) ≤ 9 * param / (1 + 5 * param / 3) := by
  let diff := fun value : ℝ => 9 * value / (1 + 5 * value / 3) - log (1 + 9 * value)
  have hd (value : ℝ) (hv : 0 ≤ value) : HasDerivAt diff
      (9 / (1 + 5 * value / 3) ^ 2 - 9 / (1 + 9 * value)) value := by
    have ha : 0 < 1 + 5 * value / 3 := by positivity
    have hb : 0 < 1 + 9 * value := by positivity
    have hnum := (hasDerivAt_id value).const_mul (9 : ℝ)
    have hden := (hasDerivAt_const value (1 : ℝ)).add
      (((hasDerivAt_id value).const_mul (5 : ℝ)).div_const 3)
    have hlog := ((hasDerivAt_const value (1 : ℝ)).add hnum).log hb.ne'
    convert (hnum.div hden ha.ne').sub hlog using 1
    · ext point
      rfl
    · simp [id]
      field_simp [ha.ne', hb.ne']
      ring
  have hm : MonotoneOn diff (Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
    · exact fun value hv => (hd value hv.1).continuousAt.continuousWithinAt
    · intro value hv
      rw [interior_Icc] at hv
      exact (hd value hv.1.le).differentiableAt.differentiableWithinAt
    · intro value hv
      rw [interior_Icc] at hv
      have hvn := hv.1.le
      have ha : 0 < 1 + 5 * value / 3 := by positivity
      have hb : 0 < 1 + 9 * value := by positivity
      have hmul := mul_nonneg hv.1.le (sub_nonneg.mpr hv.2.le)
      rw [(hd value hv.1.le).deriv, sub_nonneg, div_le_div_iff₀ hb (sq_pos_of_pos ha)]
      nlinarith
  have h := hm (show (0 : ℝ) ∈ Icc 0 1 by norm_num) hp hp.1
  simpa [diff, sub_nonneg] using h

private theorem weight_left {param : ℝ} (hp : param ∈ Icc (0 : ℝ) 1) :
    1 / 2 ^ 18 ≤ exp (weightLog param (1 / 3)) := by
  have hfactor : exp (-5 * log (1 / 3 : ℝ)) = 3 ^ 5 := by
    rw [show (-5 : ℝ) * log (1 / 3 : ℝ) = -((5 : ℕ) * log (1 / 3 : ℝ)) by push_cast; ring,
      exp_neg, exp_nat_mul, exp_log (by norm_num)]
    norm_num
  have hb : -(27 / 2) ≤ (if param = 0 then -3 / (2 * (1 / 3 : ℝ) ^ 2)
      else log (1 + param / (1 / 3 : ℝ) ^ 2) * (-(5 + 3 / param) / 2)) := by
    split_ifs with hz
    · norm_num
    · have hpos := lt_of_le_of_ne hp.1 (Ne.symm hz)
      have hden : 0 < 1 + 5 * param / 3 := by positivity
      have hs : 0 ≤ (5 + 3 / param) / 2 := by positivity
      rw [show 1 + param / (1 / 3 : ℝ) ^ 2 = 1 + 9 * param by ring,
        neg_div, mul_neg, neg_le_neg_iff]
      calc
        _ ≤ (9 * param / (1 + 5 * param / 3)) * ((5 + 3 / param) / 2) :=
          mul_le_mul_of_nonneg_right (small_log_bound hp) hs
        _ = _ := by
          field_simp [hz, hden.ne']
          ring
  have hex : exp (27 / 2 : ℝ) ≤ 3 ^ 14 := by
    calc
      _ ≤ exp ((14 : ℕ) * 1) := exp_le_exp.mpr (by norm_num)
      _ ≤ _ := by rw [exp_nat_mul]; gcongr; exact exp_one_lt_three.le
  have hlower : (1 : ℝ) / 3 ^ 14 ≤ exp (-(27 / 2)) := by
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (exp_pos _) hex
  rw [weightLog, exp_add, hfactor]
  calc
    _ ≤ (3 : ℝ) ^ 5 * (1 / 3 ^ 14) := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (hlower.trans (exp_le_exp.mpr hb)) (by positivity)

private theorem weight_right {param : ℝ} (hp : param ∈ Icc (0 : ℝ) 1) :
    1 / 2 ^ 18 ≤ exp (weightLog param 12) := by
  have hfactor : exp (-5 * log (12 : ℝ)) = 1 / 12 ^ 5 := by
    rw [show (-5 : ℝ) * log (12 : ℝ) = -((5 : ℕ) * log (12 : ℝ)) by push_cast; ring,
      exp_neg, exp_nat_mul, exp_log (by norm_num), one_div]
  have hb : -(4 / 144) ≤ (if param = 0 then -3 / (2 * (12 : ℝ) ^ 2)
      else log (1 + param / (12 : ℝ) ^ 2) * (-(5 + 3 / param) / 2)) := by
    split_ifs with hz
    · norm_num
    · have hpos := lt_of_le_of_ne hp.1 (Ne.symm hz)
      have hbase : 0 < 1 + param / (12 : ℝ) ^ 2 := by positivity
      have hs : 0 ≤ (5 + 3 / param) / 2 := by positivity
      rw [neg_div, mul_neg, neg_le_neg_iff]
      calc
        _ ≤ (param / (12 : ℝ) ^ 2) * ((5 + 3 / param) / 2) :=
          mul_le_mul_of_nonneg_right (by linarith [log_le_sub_one_of_pos hbase]) hs
        _ = (5 * param + 3) / 288 := by
          field_simp [hz]
          ring
        _ ≤ _ := by linarith [hp.2]
  rw [weightLog, exp_add, hfactor]
  calc
    _ ≤ (1 : ℝ) / 12 ^ 5 * (-(4 / 144) + 1) := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left ((add_one_le_exp _).trans (exp_le_exp.mpr hb)) (by positivity)

theorem radial_strip_buffer_weight_drift : Cartan.Spec.radial_strip_buffer_weight_drift := by
  intro param hp
  have hrad : Continuous (radialVariable param) :=
    continuous_iff_continuousAt.mpr fun time => (radial_deriv hp.1 time).continuousAt
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [strip_eq hp.1 (by norm_num) (by norm_num)]
    exact isCompact_Icc
  · intro time ht
    have hr : 0 < radialVariable param time := lt_of_lt_of_le (by norm_num) ht.1
    have heq : EqOn (radialWeight param) (fun value => exp (weightLog param (radialVariable param value)))
        (timeStrip param (1 / 3) 12) := fun _ hv =>
      weight_eq_exp hp.1 (lt_of_lt_of_le (by norm_num) hv.1)
    exact ((continuous_exp.continuousAt.comp ((weight_log_deriv hp.1 hr).continuousAt.comp
      hrad.continuousAt)).continuousWithinAt).congr heq (heq ht)
  · intro time ht
    refine ⟨?_, drift_bound hp.1 ht⟩
    rw [weight_eq_exp hp.1 (lt_of_lt_of_le (by norm_num) ht.1)]
    rcases le_total (weightLog param (1 / 3)) (weightLog param 12) with h | h
    · have hm := weight_min hp.1 ht.1 ht.2
      rw [min_eq_left h] at hm
      exact (weight_left hp).trans (exp_le_exp.mpr hm)
    · have hm := weight_min hp.1 ht.1 ht.2
      rw [min_eq_right h] at hm
      exact (weight_right hp).trans (exp_le_exp.mpr hm)
  · intro center hc width _ hw
    have hleft : (1 / 128 : ℝ) ≤ radialTime param (3 / 8) - radialTime param (1 / 3) := by
      have hgap := radial_gap hp.1 (low := 1 / 3) (high := 3 / 8) (bound := 2)
        (by norm_num) (by norm_num) (by
          rw [sqrt_le_iff]
          exact ⟨by norm_num, by linarith [hp.2]⟩)
      linarith
    have hright : (1 / 128 : ℝ) ≤ radialTime param 12 - radialTime param 11 := by
      have hgap := radial_gap hp.1 (low := 11) (high := 12) (bound := 13)
        (by norm_num) (by norm_num) (by
          rw [sqrt_le_iff]
          exact ⟨by norm_num, by linarith [hp.2]⟩)
      linarith
    rw [strip_eq hp.1 (by norm_num) (by norm_num)] at hc ⊢
    intro time ht
    exact ⟨by linarith [hc.1, ht.1], by linarith [hc.2, ht.2]⟩

end Cartan.Proof
