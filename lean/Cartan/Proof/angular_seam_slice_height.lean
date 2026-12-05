import Cartan.Spec.angular_seam_slice_height

open Set MeasureTheory
open scoped ContDiff

namespace Cartan.Proof

private theorem truncated_reciprocal_integral {angle : ℝ}
    (hangle : 0 ≤ angle) (hcut : angle ≤ Real.pi / 6 - 1 / 2 ^ 42) :
    (∫ z in (0 : ℝ)..angle, (3 * Real.cos (3 * z))⁻¹) ≤ 4 := by
  have cosLower (z : ℝ) (hz : z ∈ Icc 0 angle) :
      (1 : ℝ) / 2 ^ 42 ≤ Real.cos (3 * z) := by
    have hgap : (1 : ℝ) / 2 ^ 42 ≤ Real.pi / 2 - 3 * z := by
      linarith [hz.2]
    rw [show 3 * z = Real.pi / 2 - (Real.pi / 2 - 3 * z) by ring,
      Real.cos_pi_div_two_sub]
    have hs := Real.mul_le_sin (by linarith : 0 ≤ Real.pi / 2 - 3 * z)
      (by linarith [hz.1] : Real.pi / 2 - 3 * z ≤ Real.pi / 2)
    have hcoef : (1 : ℝ) / 2 ≤ 2 / Real.pi :=
      (le_div_iff₀ Real.pi_pos).2 (by linarith [Real.pi_lt_four])
    have hg : 3 * ((1 : ℝ) / 2 ^ 42) ≤ Real.pi / 2 - 3 * z := by
      linarith [hz.2]
    have hm := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ Real.pi / 2 - 3 * z by linarith)
    linarith
  have cosPos (z : ℝ) (hz : z ∈ Icc 0 angle) : 0 < Real.cos (3 * z) :=
    lt_of_lt_of_le (by positivity) (cosLower z hz)
  have sinNonneg (z : ℝ) (hz : z ∈ Icc 0 angle) : 0 ≤ Real.sin (3 * z) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hz.1])
      (by linarith [hz.2, Real.pi_pos])
  let primitive (z : ℝ) := (Real.log (1 + Real.sin (3 * z)) - Real.log (Real.cos (3 * z))) / 9
  have hprimitive (z : ℝ) (hz : z ∈ uIcc 0 angle) :
      HasDerivAt primitive (3 * Real.cos (3 * z))⁻¹ z := by
    rw [uIcc_of_le hangle] at hz
    have hc := (cosPos z hz).ne'
    have hs : 1 + Real.sin (3 * z) ≠ 0 := by linarith [sinNonneg z hz]
    have hlinear := (hasDerivAt_id z).const_mul (3 : ℝ)
    have hsin := (hlinear.sin.const_add 1).log hs
    have hcos := hlinear.cos.log hc
    convert (hsin.sub hcos).div_const 9 using 1
    · rfl
    · simp only [id_eq, mul_one]
      field_simp [hc, hs]
      linear_combination -9 * Real.sin_sq_add_cos_sq (3 * z)
  have hint : IntervalIntegrable (fun z : ℝ => (3 * Real.cos (3 * z))⁻¹) volume 0 angle := by
    apply ContinuousOn.intervalIntegrable_of_Icc hangle
    have hw : Continuous (fun z : ℝ => 3 * Real.cos (3 * z)) :=
      continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    exact hw.continuousOn.inv₀ (fun z hz => mul_ne_zero (by norm_num) (cosPos z hz).ne')
  have hargPos : 0 < (1 + Real.sin (3 * angle)) / Real.cos (3 * angle) :=
    div_pos (by linarith [sinNonneg angle ⟨hangle, le_rfl⟩]) (cosPos angle ⟨hangle, le_rfl⟩)
  have harg : (1 + Real.sin (3 * angle)) / Real.cos (3 * angle) ≤ (2 : ℝ) ^ 43 := by
    apply (div_le_iff₀ (cosPos angle ⟨hangle, le_rfl⟩)).2
    have hmul := mul_le_mul_of_nonneg_left (cosLower angle ⟨hangle, le_rfl⟩)
      (show 0 ≤ (2 : ℝ) ^ 43 by positivity)
    norm_num at hmul
    linarith [Real.sin_le_one (3 * angle)]
  have hlog := (Real.log_le_log_iff hargPos (by positivity)).2 harg
  rw [Real.log_pow, Real.log_div (by linarith [sinNonneg angle ⟨hangle, le_rfl⟩])
    (cosPos angle ⟨hangle, le_rfl⟩).ne'] at hlog
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprimitive hint]
  dsimp [primitive]
  norm_num at hlog ⊢
  linarith [Real.log_two_lt_d9]

theorem angular_seam_slice_height : Cartan.Spec.angular_seam_slice_height := by
  intro profile time amplitude hamp hregular hseam hspeed henergy angle hangle
  let endpoint := Real.pi / 6
  let cutoff := endpoint - (1 : ℝ) / 2 ^ 42
  let slice (z : ℝ) := profile (time, z)
  let slope (z : ℝ) := fderiv ℝ profile (time, z) (0, 1)
  let weight (z : ℝ) := 3 * Real.cos (3 * z)
  change angle ∈ Icc 0 endpoint at hangle
  have hcut : 0 ≤ cutoff := by dsimp [cutoff, endpoint]; linarith [Real.pi_gt_three]
  have hcutEnd : cutoff ≤ endpoint := sub_le_self _ (by positivity)
  have hderiv (z : ℝ) (hz : z ∈ Icc 0 endpoint) : HasDerivAt slice (slope z) z := by
    exact ((hregular z hz).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt z
      ((hasDerivAt_const z time).prodMk (hasDerivAt_id z))
  have hcont : ContinuousOn slope (Icc 0 endpoint) := by
    intro z hz
    have hpair : Continuous (fun x : ℝ => (time, x)) := continuous_const.prodMk continuous_id
    have hmaps := ((hregular z hz).continuousAt_fderiv (by norm_num)).comp hpair.continuousAt
    exact (hmaps.clm_apply (g := fun _ => (0, 1)) continuousAt_const).continuousWithinAt
  have hwcont : Continuous weight :=
    continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hwnonneg (z : ℝ) (hz : z ∈ Icc 0 endpoint) : 0 ≤ weight z := by
    apply mul_nonneg (by norm_num) (Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩)
    · linarith [hz.1, Real.pi_pos]
    · exact (show 3 * z ≤ Real.pi / 2 by have := hz.2; dsimp [endpoint] at this; linarith)
  have hwpos (z : ℝ) (hz : z ∈ Icc 0 cutoff) : 0 < weight z := by
    apply mul_pos (by norm_num) (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩)
    · linarith [hz.1, Real.pi_pos]
    · have := hz.2
      dsimp [cutoff, endpoint] at this
      linarith
  have hftc {left right : ℝ} (hl : 0 ≤ left) (hlr : left ≤ right) (hr : right ≤ endpoint) :
      (∫ z in left..right, slope z) = slice right - slice left := by
    have hsubset := Icc_subset_Icc hl hr
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · rw [uIcc_of_le hlr]
      exact fun z hz => hderiv z (hsubset hz)
    · exact ContinuousOn.intervalIntegrable_of_Icc hlr (hcont.mono hsubset)
  have hinner (right : ℝ) (hr : right ∈ Icc 0 cutoff) : |slice right| ≤ 2 * amplitude := by
    have hsubCut := Icc_subset_Icc (le_refl (0 : ℝ)) hr.2
    have hsub := Icc_subset_Icc (le_refl (0 : ℝ)) (hr.2.trans hcutEnd)
    have hslope := (hcont.mono hsub).intervalIntegrable_of_Icc (μ := volume) hr.1
    have hdensity := (hcont.pow 2).mul hwcont.continuousOn
    have hpart := (hdensity.mono hsub).intervalIntegrable_of_Icc (μ := volume) hr.1
    have hinv : IntervalIntegrable (fun z => (weight z)⁻¹) volume 0 right :=
      (hwcont.continuousOn.inv₀ (fun z hz => (hwpos z (hsubCut hz)).ne')).intervalIntegrable_of_Icc hr.1
    have hwhole : (∫ z in (0 : ℝ)..endpoint, slope z ^ 2 * weight z) ≤ amplitude ^ 2 := by
      rw [intervalIntegral.integral_of_le (hcut.trans hcutEnd), ← integral_Icc_eq_integral_Ioc]
      exact henergy
    have hbudget : (∫ z in (0 : ℝ)..right, slope z ^ 2 * weight z) ≤ amplitude ^ 2 := by
      refine le_trans (intervalIntegral.integral_mono_interval le_rfl hr.1 (hr.2.trans hcutEnd)
        ?_ (hdensity.intervalIntegrable_of_Icc (hcut.trans hcutEnd))) hwhole
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
      exact mul_nonneg (sq_nonneg _) (hwnonneg z ⟨hz.1.le, hz.2⟩)
    have hrecip : (∫ z in (0 : ℝ)..right, (weight z)⁻¹) ≤ 4 :=
      truncated_reciprocal_integral hr.1 hr.2
    let scale := slice right / 4
    have hsquare := intervalIntegral.integral_mono_on hr.1 (hslope.const_mul (2 * scale))
      (hpart.add (hinv.const_mul (scale ^ 2)))
      (fun z hz => show 2 * scale * slope z ≤ slope z ^ 2 * weight z + scale ^ 2 * (weight z)⁻¹ by
        have hw := hwpos z (hsubCut hz)
        apply (le_of_mul_le_mul_right ?_ hw)
        have heq : (weight z)⁻¹ * weight z = 1 := inv_mul_cancel₀ hw.ne'
        rw [add_mul, mul_assoc (scale ^ 2), heq, mul_one]
        nlinarith [sq_nonneg (slope z * weight z - scale)])
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hpart
      (hinv.const_mul (scale ^ 2)), intervalIntegral.integral_const_mul,
      hftc le_rfl hr.1 (hr.2.trans hcutEnd), show slice 0 = 0 from hseam, sub_zero] at hsquare
    have hscaled := mul_le_mul_of_nonneg_left hrecip (sq_nonneg scale)
    apply abs_le_of_sq_le_sq _ (by positivity)
    dsimp [scale] at hsquare hscaled
    nlinarith only [hsquare, hscaled, hbudget]
  change |slice angle| ≤ _
  by_cases hle : angle ≤ cutoff
  · exact (hinner angle ⟨hangle.1, hle⟩).trans (le_add_of_nonneg_left (by positivity))
  · have hca := le_of_not_ge hle
    have htail := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := slope) (a := cutoff) (b := angle) (C := 2) (by
        rw [uIoc_of_le hca]
        intro z hz
        simpa only [Real.norm_eq_abs] using hspeed z ⟨hcut.trans hz.1.le, hz.2.trans hangle.2⟩)
    rw [Real.norm_eq_abs, hftc hcut hca hangle.2, abs_of_nonneg (sub_nonneg.mpr hca)] at htail
    calc
      |slice angle| ≤ |slice angle - slice cutoff| + |slice cutoff| := by
        simpa only [sub_add_cancel] using abs_add_le (slice angle - slice cutoff) (slice cutoff)
      _ ≤ 1 / 2 ^ 41 + 2 * amplitude := by
        have hwidth : angle - cutoff ≤ (1 : ℝ) / 2 ^ 42 := by
          dsimp [cutoff]
          linarith [hangle.2]
        linarith [hinner cutoff ⟨hcut, le_rfl⟩]

end Cartan.Proof
