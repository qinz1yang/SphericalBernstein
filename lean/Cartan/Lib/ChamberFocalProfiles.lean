import Mathlib

noncomputable section

open Set Filter Real MeasureTheory
open scoped Topology ContDiff

namespace Cartan.ChamberFocalProfiles

def gapSlope (gap : ℝ) := (√(1 + (log gap) ^ 2))⁻¹ * gap⁻¹

theorem gapSlope_nonneg {gap : ℝ} (hg : 0 ≤ gap) : 0 ≤ gapSlope gap := by
  unfold gapSlope
  positivity

def focal (level : ℕ) (gap : ℝ) :=
  if 0 < gap then smoothTransition (level + arsinh (log gap)) else 0

def innerRadius (level : ℕ) := exp (sinh (-(level : ℝ)))

theorem innerRadius_pos (level : ℕ) : 0 < innerRadius level := exp_pos _

theorem focal_zero {level : ℕ} {gap : ℝ} (h : gap ≤ innerRadius level) : focal level gap = 0 := by
  unfold focal
  split_ifs with hg
  · apply smoothTransition.zero_of_nonpos
    have hh := (log_le_iff_le_exp hg).2 h
    have hh' := arsinh_strictMono.monotone hh
    rw [arsinh_sinh] at hh'
    linarith
  · rfl

private theorem focal_germ {level : ℕ} {gap : ℝ} (hg : 0 < gap) :
    focal level =ᶠ[𝓝 gap] fun t => smoothTransition (level + arsinh (log t)) := by
  filter_upwards [lt_mem_nhds hg] with t ht using if_pos ht

theorem focal_smooth (level : ℕ) : ContDiff ℝ ∞ (focal level) := by
  rw [contDiff_iff_contDiffAt]
  intro gap
  by_cases hg : 0 < gap
  · apply ContDiffAt.congr_of_eventuallyEq _ (focal_germ hg)
    exact smoothTransition.contDiffAt.comp _ (contDiffAt_const.add (contDiffAt_id.log hg.ne').arsinh)
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds ((not_lt.mp hg).trans_lt (innerRadius_pos level))] with t ht
    exact focal_zero ht.le

theorem focal_bounds (level : ℕ) (gap : ℝ) : 0 ≤ focal level gap ∧ focal level gap ≤ 1 := by
  unfold focal
  split_ifs
  · exact ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  · norm_num

theorem focal_eventually_one {gap : ℝ} (hg : 0 < gap) :
    ∀ᶠ level : ℕ in atTop, focal level =ᶠ[𝓝 gap] fun _ => 1 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (1 - arsinh (log gap))] with n hn
  have hc : ContinuousAt (fun t : ℝ => (n : ℝ) + arsinh (log t)) gap :=
    continuousAt_const.add (continuous_arsinh.continuousAt.comp (continuousAt_log hg.ne'))
  filter_upwards [focal_germ (level := n) hg, hc.tendsto.eventually_const_lt (by linarith :
    1 < (n : ℝ) + arsinh (log gap))] with t he ht
  exact he.trans (smoothTransition.one_of_one_le ht.le)

def seam (level : ℕ) (angle : ℝ) := smoothTransition (((level : ℝ) + 1) * angle - 1)

theorem seam_smooth (level : ℕ) : ContDiff ℝ ∞ (seam level) := by unfold seam; fun_prop

theorem seam_zero {level : ℕ} {angle : ℝ} (h : angle ≤ 1 / ((level : ℝ) + 1)) :
    seam level angle = 0 := by
  apply smoothTransition.zero_of_nonpos
  have := (le_div_iff₀ (by positivity : 0 < (level : ℝ) + 1)).mp h
  linarith [mul_comm ((level : ℝ) + 1) angle]

theorem seam_eventually_one {angle : ℝ} (ha : 0 < angle) :
    ∀ᶠ level : ℕ in atTop, seam level =ᶠ[𝓝 angle] fun _ => 1 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (2 / angle)] with n hn
  have h : 2 < ((n : ℝ) + 1) * angle := by nlinarith [(div_lt_iff₀ ha).mp hn]
  have hc : Continuous (fun t : ℝ => ((n : ℝ) + 1) * t) := by fun_prop
  filter_upwards [(hc.tendsto angle).eventually_const_lt h] with t ht
  exact smoothTransition.one_of_one_le (by linarith : 1 ≤ ((n : ℝ) + 1) * t - 1)

private theorem transition_deriv_zero {x : ℝ} (hx : x < 0 ∨ 1 < x) : deriv smoothTransition x = 0 := by
  rcases hx with h | h
  · have he : smoothTransition =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [gt_mem_nhds h] with y hy using smoothTransition.zero_of_nonpos hy.le
    simpa using he.deriv_eq
  · have he : smoothTransition =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [lt_mem_nhds h] with y hy using smoothTransition.one_of_one_le hy.le
    simpa using he.deriv_eq

private theorem transition_bound : ∃ bound : ℝ, 0 ≤ bound ∧ ∀ x, |deriv smoothTransition x| ≤ bound := by
  have hc := (smoothTransition.contDiff (n := 1)).continuous_deriv (by simp)
  obtain ⟨bound, hb⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max bound 0, le_max_right .., fun x => ?_⟩
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · exact (hb x hx).trans (le_max_left ..)
  · rw [transition_deriv_zero (by by_contra! hh; exact hx hh), abs_zero]
    exact le_max_right ..

theorem profile_deriv_bounds : ∃ bound : ℝ, 0 ≤ bound ∧ ∀ level : ℕ,
    (∀ gap, 0 < gap → |deriv (focal level) gap| ≤ bound * gapSlope gap) ∧
    (∀ angle, 0 ≤ angle → |deriv (seam level) angle| * (angle + 1 / ((level : ℝ) + 1)) ≤ 3 * bound) := by
  obtain ⟨bound, hb, hbound⟩ := transition_bound
  refine ⟨bound, hb, fun n => ⟨?_, ?_⟩⟩
  · intro gap hg
    have hd := ((smoothTransition.contDiff (n := 1)).differentiable (by simp)).differentiableAt.hasDerivAt.comp gap
      (((hasDerivAt_arsinh _).comp gap (hasDerivAt_log hg.ne')).const_add (n : ℝ))
    simp only [Function.comp_def] at hd
    rw [(focal_germ hg).deriv_eq, hd.deriv, abs_mul]
    change _ * |gapSlope gap| ≤ _
    rw [abs_of_nonneg (gapSlope_nonneg hg.le)]
    exact mul_le_mul_of_nonneg_right (hbound _) (gapSlope_nonneg hg.le)
  · intro angle ha
    let scale : ℝ := n + 1
    have hs : 0 < scale := by dsimp [scale]; positivity
    have hd := ((smoothTransition.contDiff (n := 1)).differentiable (by simp)).differentiableAt.hasDerivAt.comp angle
      (((hasDerivAt_id angle).const_mul scale).sub_const 1)
    change |deriv (fun t : ℝ => smoothTransition (scale * t - 1)) angle| * (angle + 1 / scale) ≤ _
    simp only [Function.comp_def, id_eq, mul_one] at hd
    rw [hd.deriv, abs_mul, abs_of_pos hs, mul_assoc]
    by_cases hh : 2 < scale * angle
    · rw [transition_deriv_zero (Or.inr (by linarith)), abs_zero, zero_mul]; positivity
    · have hh' : scale * (angle + 1 / scale) ≤ 3 := by
        rw [mul_add, mul_one_div_cancel hs.ne']; linarith
      exact (mul_le_mul (hbound _) hh' (by positivity) hb).trans_eq (mul_comm ..)

def angularEnvelope (width angle : ℝ) := 1 + gapSlope (width - angle)

theorem angularEnvelope_one_le {width angle : ℝ} (ha : angle ≤ width) : 1 ≤ angularEnvelope width angle :=
  le_add_of_nonneg_right (gapSlope_nonneg (sub_nonneg.mpr ha))

theorem integrable_angularEnvelope :
    IntegrableOn (fun z => cos (3 * z) * (angularEnvelope (π / 6) z) ^ 2) (Ioo 0 (π / 6)) := by
  let width := π / 6
  have hw : 0 < width := by dsimp [width]; positivity
  let cauchy := fun t : ℝ => (t * (1 + (log t) ^ 2))⁻¹
  have hi : IntegrableOn cauchy (Ioi 0) := by
    simpa [cauchy] using integrableOn_Ioi_zero_inv_mul_one_add_log_sq (b := 1) one_ne_zero
  have hint : IntervalIntegrable cauchy volume 0 width :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hw.le).2 (hi.mono_set Ioc_subset_Ioi_self)
  have hflip : IntervalIntegrable (fun t => cauchy (width - t)) volume 0 width := by
    simpa using (hint.comp_sub_left width).symm
  have hic := (intervalIntegrable_iff_integrableOn_Ioc_of_le hw.le).mp hflip
  have hc : IntegrableOn (fun z : ℝ => 2 + 6 * cauchy (width - z)) (Ioo 0 width) :=
    (integrableOn_const (measure_Ioo_lt_top.ne)).add ((hic.mono_set Ioo_subset_Ioc_self).const_mul 6)
  apply hc.mono'
  · apply Measurable.aestronglyMeasurable
    unfold angularEnvelope gapSlope; fun_prop
  filter_upwards [ae_restrict_mem (measurableSet_Ioo (a := (0 : ℝ)) (b := width))] with z hz
  have ht : 0 < width - z := sub_pos.mpr hz.2
  have hp : 0 ≤ cos (3 * z) := Real.cos_nonneg_of_mem_Icc (by
    dsimp [width] at hz; constructor <;> linarith [hz.1, hz.2, pi_pos])
  have hcos : cos (3 * z) ≤ 3 * (width - z) := by
    rw [show 3 * z = π / 2 - 3 * (width - z) by dsimp [width]; ring, Real.cos_pi_div_two_sub]
    exact Real.sin_le (by positivity)
  have hg : (width - z) * gapSlope (width - z) ^ 2 = cauchy (width - z) := by
    have hs : 0 < 1 + (log (width - z)) ^ 2 := by positivity
    unfold gapSlope cauchy
    rw [mul_pow, inv_pow, Real.sq_sqrt hs.le]
    field_simp
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp (sq_nonneg _))]
  change cos (3 * z) * (1 + gapSlope (width - z)) ^ 2 ≤ _
  have hh : (1 + gapSlope (width - z)) ^ 2 ≤ 2 + 2 * gapSlope (width - z) ^ 2 := by
    nlinarith [sq_nonneg (1 - gapSlope (width - z))]
  calc
    _ ≤ cos (3 * z) * (2 + 2 * gapSlope (width - z) ^ 2) := mul_le_mul_of_nonneg_left hh hp
    _ ≤ 2 + 6 * cauchy (width - z) := by
      nlinarith [cos_le_one (3 * z), mul_le_mul_of_nonneg_right hcos (sq_nonneg (gapSlope (width - z)))]

end Cartan.ChamberFocalProfiles
