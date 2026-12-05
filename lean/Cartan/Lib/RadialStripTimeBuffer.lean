import Cartan.Lib.SignedRadialStrips

noncomputable section

open Set Real

namespace Cartan.AngularCylinder

def stripTime (param radius : ℝ) : ℝ :=
  if param = 0 then log radius else arsinh (radius / √param)

theorem timeStrip_eq_Icc {param lower upper : ℝ} (hp : 0 ≤ param)
    (hl : 0 < lower) (hu : 0 < upper) :
    timeStrip param lower upper = Icc (stripTime param lower) (stripTime param upper) := by
  ext time
  by_cases hz : param = 0
  · simpa [timeStrip, radialVariable, stripTime, hz, log_le_iff_le_exp hl, le_log_iff_exp_le hu]
  · have hs := sqrt_pos.2 (lt_of_le_of_ne hp (Ne.symm hz))
    simp only [timeStrip, mem_preimage, mem_Icc, radialVariable, stripTime, if_neg hz]
    rw [← arsinh_sinh time, arsinh_le_arsinh, sinh_arsinh, arsinh_le_arsinh]
    constructor
    · rintro ⟨left, right⟩
      exact ⟨(div_le_iff₀ hs).2 (by linarith), (le_div_iff₀ hs).2 (by linarith)⟩
    · rintro ⟨left, right⟩
      exact ⟨by linarith [(div_le_iff₀ hs).1 left], by linarith [(le_div_iff₀ hs).1 right]⟩

theorem hasDerivAt_stripTime {param radius : ℝ} (hp : 0 ≤ param) (hr : 0 < radius) :
    HasDerivAt (stripTime param) (1 / √(radius ^ 2 + param)) radius := by
  by_cases hz : param = 0
  · subst param
    change HasDerivAt (fun radius => stripTime 0 radius) _ _
    simpa [stripTime, Real.sqrt_sq, hr.le, one_div] using hasDerivAt_log hr.ne'
  · have hs := sqrt_pos.2 (lt_of_le_of_ne hp (Ne.symm hz))
    have heq : √(1 + (radius / √param) ^ 2) * √param = √(radius ^ 2 + param) := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      rw [div_pow, sq_sqrt hp]
      field_simp; ring
    have derivative := (hasDerivAt_arsinh (radius / √param)).comp radius
      ((hasDerivAt_id radius).div_const (√param))
    change HasDerivAt (fun radius => stripTime param radius) _ _
    simpa only [stripTime, if_neg hz, Function.comp_def, id_eq, one_div, ← mul_inv, heq] using derivative

private theorem stripTime_gap {param lower upper cap : ℝ} (hp : 0 ≤ param) (hm : param ≤ 1)
    (hlo : 0 < lower) (hlt : lower < upper) (hcap : 0 < cap) (bound : upper ^ 2 + 1 ≤ cap ^ 2) :
    (upper - lower) / cap ≤ stripTime param upper - stripTime param lower := by
  have hd := fun radius (hr : radius ∈ Icc lower upper) =>
    hasDerivAt_stripTime hp (lt_of_lt_of_le hlo hr.1)
  obtain ⟨mid, hmid, slope⟩ := exists_hasDerivAt_eq_slope (stripTime param)
    (fun radius => 1 / √(radius ^ 2 + param)) hlt
    (fun radius hr => (hd radius hr).continuousAt.continuousWithinAt)
    (fun radius hr => hd radius (Ioo_subset_Icc_self hr))
  have hr : 0 < mid := hlo.trans hmid.1
  have root_pos : 0 < √(mid ^ 2 + param) := sqrt_pos.2 (by positivity)
  have root_le : √(mid ^ 2 + param) ≤ cap := (Real.sqrt_le_left hcap.le).2 (by
    nlinarith [sq_le_sq' (by linarith : -upper ≤ mid) hmid.2.le])
  have low := one_div_le_one_div_of_le root_pos root_le
  rw [slope] at low
  have result := (le_div_iff₀ (sub_pos.2 hlt)).1 low
  simpa [div_eq_inv_mul] using result

theorem coreTime_buffer {param time width : ℝ} (hp : param ∈ Icc 0 1)
    (hc : time ∈ timeStrip param (3 / 8) 11) (hw : width ≤ 1 / 128) :
    Icc (time - width) (time + width) ⊆ timeStrip param (1 / 3) 12 := by
  rw [timeStrip_eq_Icc hp.1 (by norm_num) (by norm_num)] at hc ⊢
  have left := stripTime_gap (lower := 1 / 3) (upper := 3 / 8) (cap := 2) hp.1 hp.2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have right := stripTime_gap (lower := 11) (upper := 12) (cap := 13) hp.1 hp.2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rintro other ⟨hl, hr⟩
  exact ⟨by linarith [hc.1], by linarith [hc.2]⟩

theorem radialDrift_buffer_le {param time : ℝ} (hp : 0 ≤ param)
    (ht : time ∈ timeStrip param (1 / 3) 12) : |radialDrift param time| ≤ 22 := by
  let radius := radialVariable param time
  have hr : 1 / 3 ≤ radius := ht.1
  have hpos : 0 < radius := by linarith
  have hroot : radius ≤ √(radius ^ 2 + param) := Real.le_sqrt_of_sq_le (by linarith)
  have denom : 0 < radius * √(radius ^ 2 + param) := mul_pos hpos (hpos.trans_le hroot)
  change |(3 - 5 * radius ^ 2) / (radius * _)| ≤ 22
  rw [abs_div, abs_of_pos denom, div_le_iff₀ denom, abs_le]
  have hsq : (1 / 3 : ℝ) ^ 2 ≤ radius ^ 2 := sq_le_sq' (by linarith) hr
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hroot hpos.le]

end Cartan.AngularCylinder
