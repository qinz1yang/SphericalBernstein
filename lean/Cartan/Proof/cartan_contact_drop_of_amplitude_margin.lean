import Cartan.Spec.cartan_contact_drop_of_amplitude_margin
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace Cartan.Proof

theorem cartan_contact_drop_of_amplitude_margin :
    Cartan.Spec.cartan_contact_drop_of_amplitude_margin := by
  intro moving param logq label amp shape hamp hmargin
  let traceAt : ℝ → ℝ := fun height =>
    Cartan.contactTrace (Cartan.angularSlice moving param) param
      (fun time angle => height * shape time angle) logq label
  have hzero := abs_nonneg amp |>.trans hamp
  have hderiv (scale : ℝ) (hscale : |scale| ≤ 1 / 2 ^ 20) :
      deriv traceAt scale < -1 := by
    have h := hmargin scale hscale
    change 1 < -deriv traceAt scale at h
    linarith
  have hdiff (scale : ℝ) (hscale : |scale| ≤ 1 / 2 ^ 20) :
      DifferentiableAt ℝ traceAt scale := by
    by_contra h
    have hlt := hderiv scale hscale
    rw [deriv_zero_of_not_differentiableAt h] at hlt
    linarith
  have hslope (left right : ℝ) (horder : left < right)
      (hleft : |left| ≤ 1 / 2 ^ 20) (hright : |right| ≤ 1 / 2 ^ 20) :
      ∃ scale, deriv traceAt scale < -1 ∧
        traceAt right - traceAt left = (right - left) * deriv traceAt scale := by
    have hwindow (scale : ℝ) (hlo : left ≤ scale) (hhi : scale ≤ right) :
        |scale| ≤ 1 / 2 ^ 20 :=
      abs_le.mpr ⟨(abs_le.mp hleft).1.trans hlo, hhi.trans (abs_le.mp hright).2⟩
    obtain ⟨scale, hmem, hs⟩ := exists_deriv_eq_slope traceAt horder
      (fun point hp => (hdiff point (hwindow point hp.1 hp.2)).continuousAt.continuousWithinAt)
      (fun point hp => (hdiff point (hwindow point hp.1.le hp.2.le)).differentiableWithinAt)
    refine ⟨scale, hderiv scale (hwindow scale hmem.1.le hmem.2.le), ?_⟩
    simpa only [mul_comm] using (eq_div_iff (sub_ne_zero.mpr horder.ne')).mp hs |>.symm
  have hzeroTrace : traceAt 0 =
      Cartan.contactTrace (Cartan.angularSlice moving param) param
        (fun _ _ => 0) logq label := by
    simp [traceAt]
  change amp * (traceAt amp - _) ≤ -(amp ^ 2)
  rw [← hzeroTrace]
  have hzeroWindow : |(0 : ℝ)| ≤ 1 / 2 ^ 20 := by simpa only [abs_zero] using hzero
  rcases lt_trichotomy amp 0 with hneg | rfl | hpos
  · obtain ⟨scale, hlt, hs⟩ := hslope amp 0 hneg hamp hzeroWindow
    have heq : traceAt amp - traceAt 0 = amp * deriv traceAt scale := by linarith
    rw [heq, ← mul_assoc, ← pow_two]
    simpa only [mul_neg_one] using mul_le_mul_of_nonneg_left hlt.le (sq_nonneg amp)
  · simp
  · obtain ⟨scale, hlt, hs⟩ := hslope 0 amp hpos hzeroWindow hamp
    rw [sub_zero] at hs
    rw [hs, ← mul_assoc, ← pow_two]
    simpa only [mul_neg_one] using mul_le_mul_of_nonneg_left hlt.le (sq_nonneg amp)

end Cartan.Proof
