import Cartan.Lib.SignedRadialStrips

noncomputable section

open Real Set

namespace Cartan.AngularCylinder

private def penalty (param radius : ℝ) :=
  if param = 0 then 3 / (2 * radius ^ 2) else (5 + 3 / param) / 2 * log (1 + param / radius ^ 2)

private def logWeight (param radius : ℝ) := -(5 * log radius) - penalty param radius

private theorem hasDerivAt_logWeight {param radius : ℝ} (hp : 0 ≤ param) (hr : 0 < radius) :
    HasDerivAt (logWeight param) ((3 - 5 * radius ^ 2) / (radius * (radius ^ 2 + param))) radius := by
  have hlog := ((hasDerivAt_log hr.ne').const_mul 5).neg
  have hsquare := (hasDerivAt_id radius).pow 2
  have hs : radius ^ 2 ≠ 0 := by positivity
  by_cases hz : param = 0
  · subst param
    have hpen := (hasDerivAt_const radius (3 : ℝ)).div (hsquare.const_mul 2) (by simpa using hs)
    convert hlog.sub hpen using 1
    · ext value; simp [logWeight, penalty]
    · simp; field_simp; ring
  · have base : 0 < 1 + param / radius ^ 2 := by positivity
    have hpen := (((hasDerivAt_const radius param).div hsquare hs).const_add 1).log base.ne'
    convert hlog.sub (hpen.const_mul ((5 + 3 / param) / 2)) using 1
    · ext value; simp [logWeight, penalty, hz]
    · simp
      have sum_pos : 0 < radius ^ 2 + param := by positivity
      field_simp [hz, hr.ne', sum_pos.ne']
      ring

private theorem exp_logWeight {param radius : ℝ} (hp : 0 ≤ param) (hr : 0 < radius) :
    exp (logWeight param radius) = 1 / radius ^ 5 * exp (-(penalty param radius)) := by
  have power := Real.exp_nat_mul (log radius) 5
  rw [Real.exp_log hr] at power
  unfold logWeight
  rw [sub_eq_add_neg, exp_add, exp_neg, ← power]
  norm_num [one_div]

private theorem logWeight_radial {param time : ℝ} (hp : 0 ≤ param) (hr : 0 < radialVariable param time) :
    radialWeight param time = exp (logWeight param (radialVariable param time)) := by
  rw [exp_logWeight hp hr]
  unfold radialWeight penalty
  dsimp only
  split_ifs with hz
  · congr 2; ring
  · rw [show Real.rpow (1 + param / radialVariable param time ^ 2) (-(5 + 3 / param) / 2) = _ from
        Real.rpow_def_of_pos (by positivity) _]
    congr 2; ring

private theorem increase_endpoints {f slope : ℝ → ℝ} {left right : ℝ} (hl : left ≤ right)
    (hd : ∀ value ∈ Icc left right, HasDerivAt f (slope value) value)
    (hs : ∀ value ∈ Ioo left right, 0 ≤ slope value) : f left ≤ f right := by
  rcases hl.eq_or_lt with rfl | hlt
  · rfl
  obtain ⟨mid, hm, hmid⟩ := exists_hasDerivAt_eq_slope f slope hlt
    (fun value hv => (hd value hv).continuousAt.continuousWithinAt)
    (fun value hv => hd value (Ioo_subset_Icc_self hv))
  have aux := hs mid hm
  rw [hmid] at aux
  have := (le_div_iff₀ (sub_pos.mpr hlt)).1 aux
  linarith

private theorem penalty_left {param : ℝ} (hp : param ∈ Icc 0 1) : penalty param (1 / 3) ≤ 27 / 2 := by
  by_cases hz : param = 0
  · norm_num [penalty, hz]
  have pos := lt_of_le_of_ne hp.1 (Ne.symm hz)
  let den := fun value : ℝ => 1 + 5 * value / 3
  let delta := fun value : ℝ => 9 * value / den value - log (1 + 9 * value)
  have deriv_delta (value : ℝ) (hv : 0 ≤ value) : HasDerivAt delta
      (9 / den value ^ 2 - 9 / (1 + 9 * value)) value := by
    have hn : 0 < den value := by dsimp [den]; positivity
    have hden := (((hasDerivAt_id value).const_mul 5).div_const 3).const_add 1
    have hlog := (((hasDerivAt_id value).const_mul 9).const_add 1).log (by dsimp; positivity)
    convert (((hasDerivAt_id value).const_mul 9).div hden hn.ne').sub hlog using 1
    · rfl
    · simp [den]; field_simp; ring
  have left := increase_endpoints (f := delta) hp.1 (fun value hv => deriv_delta value hv.1) (by
    intro value hv
    have hn : 0 < den value := by dsimp [den]; linarith [hv.1]
    have comp : den value ^ 2 ≤ 1 + 9 * value := by
      dsimp [den]
      nlinarith [mul_nonneg hv.1.le (sub_nonneg.2 (hv.2.le.trans hp.2))]
    exact sub_nonneg.mpr (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hn) comp))
  have hlog : log (1 + 9 * param) ≤ 9 * param / den param := by simpa [delta] using left
  have fac : 0 ≤ (5 + 3 / param) / 2 := by positivity
  have heq : (5 + 3 / param) / 2 * (9 * param / den param) = 27 / 2 := by
    dsimp [den]; field_simp [hz]; ring
  have result := (mul_le_mul_of_nonneg_left hlog fac).trans heq.le
  norm_num [penalty, hz, div_eq_mul_inv, mul_comm] at result ⊢
  exact result

private theorem weight_left {param : ℝ} (hp : param ∈ Icc 0 1) :
    1 / 2 ^ 18 ≤ exp (logWeight param (1 / 3)) := by
  rw [exp_logWeight hp.1 (by norm_num)]
  have hpen := penalty_left hp
  have hexp : exp (-14 : ℝ) ≤ exp (-(penalty param (1 / 3))) := exp_le_exp.2 (by linarith)
  have bound : exp (14 : ℝ) ≤ 3 ^ 14 := by
    simpa using (Real.exp_nat_mul 1 14).le.trans (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le 14)
  rw [show (-14 : ℝ) = -(14 : ℝ) by norm_num, exp_neg] at hexp
  have hinv := one_div_le_one_div_of_le (exp_pos _) bound
  norm_num [one_div] at hinv ⊢
  linarith

private theorem weight_right {param : ℝ} (hp : param ∈ Icc 0 1) :
    1 / 2 ^ 18 ≤ exp (logWeight param 12) := by
  have hpen : penalty param 12 ≤ 4 / 144 := by
    by_cases hz : param = 0
    · norm_num [penalty, hz]
    · have pos := lt_of_le_of_ne hp.1 (Ne.symm hz)
      have hlog := log_le_sub_one_of_pos (show 0 < 1 + param / 12 ^ 2 by positivity)
      have aux := mul_le_mul_of_nonneg_left hlog (show 0 ≤ (5 + 3 / param) / 2 by positivity)
      have val : (5 + 3 / param) / 2 * (1 + param / 12 ^ 2 - 1) = (5 * param + 3) / 288 := by field_simp; ring
      rw [val] at aux
      simp only [penalty, if_neg hz]
      linarith [hp.2]
  rw [exp_logWeight hp.1 (by norm_num)]
  linarith [add_one_le_exp (-penalty param 12)]

theorem radialWeight_buffer_lower {param time : ℝ} (hp : param ∈ Icc 0 1)
    (ht : time ∈ timeStrip param (1 / 3) 12) : 1 / 2 ^ 18 ≤ radialWeight param time := by
  let radius := radialVariable param time
  have hl : 1 / 3 ≤ radius := ht.1
  have hr : radius ≤ 12 := ht.2
  have hpos : 0 < radius := by linarith
  rw [logWeight_radial hp.1 hpos]
  change _ ≤ exp (logWeight param radius)
  by_cases small : 5 * radius ^ 2 ≤ 3
  · apply (weight_left hp).trans (exp_le_exp.2 _)
    apply increase_endpoints hl (fun value hv => hasDerivAt_logWeight hp.1 (by linarith [hv.1]))
    intro value hv
    have hpos' : 0 < value := by linarith [hv.1]
    exact div_nonneg (by nlinarith [sq_le_sq' (by linarith : -radius ≤ value) hv.2.le]) (by have := hp.1; positivity)
  · apply (weight_right hp).trans (exp_le_exp.2 _)
    have inc := increase_endpoints hr (fun value hv => (hasDerivAt_logWeight hp.1 (hpos.trans_le hv.1)).neg) (by
      intro value hv
      have hpos' := hpos.trans hv.1
      exact neg_nonneg.2 (div_nonpos_of_nonpos_of_nonneg
        (by nlinarith [sq_le_sq' (by linarith : -value ≤ radius) hv.1.le]) (by have := hp.1; positivity)))
    simpa using inc

theorem continuousOn_radialWeight_buffer {param : ℝ} (hp : 0 ≤ param) :
    ContinuousOn (radialWeight param) (timeStrip param (1 / 3) 12) := by
  have hr : Continuous (radialVariable param) := by
    change Continuous (fun time => radialVariable param time)
    unfold radialVariable
    split_ifs <;> fun_prop
  have pos (time : ℝ) (ht : time ∈ timeStrip param (1 / 3) 12) : 0 < radialVariable param time := by linarith [ht.1]
  apply ContinuousOn.congr _ (fun time ht => logWeight_radial hp (pos time ht))
  intro time ht
  apply ContinuousAt.continuousWithinAt
  exact Real.continuous_exp.continuousAt.comp ((hasDerivAt_logWeight hp (pos time ht)).continuousAt.comp hr.continuousAt)

end Cartan.AngularCylinder
