import Cartan.Lib.ChamberTrialCutoff

noncomputable section

open Set MeasureTheory Filter Real
open scoped Topology ContDiff

namespace Cartan.ChamberTrialClipEnergy

open ChamberTrialCutoff

def clip (right : ℝ) (index : ℕ) (profile : ℝ → ℝ) (value : ℝ) :=
  profile value * wall index value * wall index (right - value)

theorem clip_smooth {profile : ℝ → ℝ} (hp : ContDiff ℝ ∞ profile) (right : ℝ) (index : ℕ) :
    ContDiff ℝ ∞ (clip right index profile) :=
  (hp.mul (wall_smooth index)).mul ((wall_smooth index).comp (contDiff_const.sub contDiff_id))

theorem clip_support (profile : ℝ → ℝ) (right : ℝ) (index : ℕ) :
    Function.support (clip right index profile) ⊆
      Icc (exp (-2 * width index)) (right - exp (-2 * width index)) := by
  intro value hv
  constructor
  · by_contra! h
    exact hv (by simp [clip, wall_zero h.le])
  · by_contra! h
    exact hv (by simp [clip, wall_zero (index := index) (show right - value ≤ exp (-2 * width index) by linarith)])

theorem clip_eventually {right value : ℝ} (hv : value ∈ Ioo 0 right) (family : ℕ → ℝ → ℝ) :
    ∀ᶠ index in atTop, clip right index (family index) =ᶠ[𝓝 value] family index := by
  filter_upwards [wall_eventually_one hv.1, wall_eventually_one (sub_pos.mpr hv.2)] with index hlo hhi
  have hh : ContinuousAt (fun arg : ℝ => right - arg) value := by fun_prop
  filter_upwards [hlo, hh.eventually hhi] with arg ha hb
  simp [clip, ha, hb]

theorem clip_abs_le (right : ℝ) (index : ℕ) (profile : ℝ → ℝ) (value : ℝ) :
    |clip right index profile value| ≤ |profile value| := by
  have ha := wall_mem index value
  have hb := wall_mem index (right - value)
  simp only [clip, abs_mul, abs_of_nonneg ha.1, abs_of_nonneg hb.1]
  exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) ha.1) hb.2).trans
    (mul_le_of_le_one_right (abs_nonneg _) ha.2)

def envelope (right bound gradient face : ℝ) (value : ℝ) :=
  3 * (gradient + face * (5 * bound ^ 2) * (kernel value + kernel (right - value)))

theorem envelope_integrable {right : ℝ} (hr : 0 ≤ right) (bound gradient face : ℝ) :
    IntegrableOn (envelope right bound gradient face) (Ioo 0 right) := by
  have hi : IntegrableOn kernel (Ioo 0 right) := kernel_integrable.mono_set Ioo_subset_Ioi_self
  have ii := (intervalIntegrable_iff_integrableOn_Ioo_of_le hr).2 hi
  have hj : IntegrableOn (fun value => kernel (right - value)) (Ioo 0 right) := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hr).1
    simpa only [sub_self, sub_zero] using (ii.comp_sub_left right).symm
  exact (integrable_const gradient |>.add ((hi.add hj).const_mul (face * (5 * bound ^ 2)))).const_mul 3

theorem clamp_sq (value gain : ℝ) (hg : gain ∈ Icc (0 : ℝ) 1) : (value * gain) ^ 2 ≤ value ^ 2 := by
  rw [mul_pow]
  exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith [mul_nonneg hg.1 (sub_nonneg.mpr hg.2)])

theorem clip_energy {right value : ℝ} (hv : value ∈ Ioo 0 right) {weight grad face bound : ℝ}
    (hw : 0 ≤ weight) (hf : 0 ≤ face) (hb : 0 ≤ bound) (hdiff : ∀ arg, |deriv smoothTransition arg| ≤ bound)
    {profile : ℝ → ℝ} (hp : DifferentiableAt ℝ profile value) (index : ℕ)
    (hgrad : weight * deriv profile value ^ 2 ≤ grad) (hleft : weight * profile value ^ 2 ≤ face * value)
    (hright : weight * profile value ^ 2 ≤ face * (right - value)) :
    weight * deriv (clip right index profile) value ^ 2 ≤ envelope right bound grad face value := by
  have ha := wall_mem index value
  have hc := wall_mem index (right - value)
  let first := deriv profile value * wall index value * wall index (right - value)
  let second := profile value * deriv (wall index) value * wall index (right - value)
  let third := profile value * deriv (wall index) (right - value) * wall index value
  have hd := (wall_smooth index).differentiable (by decide)
  have heq : deriv (clip right index profile) value = first + second - third := by
    have hh := (hp.hasDerivAt.mul (hd value).hasDerivAt).mul
      ((hd (right - value)).hasDerivAt.comp value ((hasDerivAt_id value).const_sub right))
    change deriv (profile * wall index * (wall index ∘ HSub.hSub right)) value = _
    rw [hh.deriv]
    dsimp [first, second, third]; ring
  have hfirst : weight * first ^ 2 ≤ grad :=
    (mul_le_mul_of_nonneg_left ((clamp_sq _ _ hc).trans (clamp_sq _ _ ha)) hw).trans hgrad
  have hsecond : weight * second ^ 2 ≤ face * (5 * bound ^ 2) * kernel value := calc
    _ ≤ weight * (profile value * deriv (wall index) value) ^ 2 := mul_le_mul_of_nonneg_left (clamp_sq _ _ hc) hw
    _ = (weight * profile value ^ 2) * deriv (wall index) value ^ 2 := by ring
    _ ≤ (face * value) * deriv (wall index) value ^ 2 := mul_le_mul_of_nonneg_right hleft (sq_nonneg _)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left (wall_energy_bound hb hdiff index hv.1) hf]
  have hthird : weight * third ^ 2 ≤ face * (5 * bound ^ 2) * kernel (right - value) := calc
    _ ≤ weight * (profile value * deriv (wall index) (right - value)) ^ 2 := mul_le_mul_of_nonneg_left (clamp_sq _ _ ha) hw
    _ = (weight * profile value ^ 2) * deriv (wall index) (right - value) ^ 2 := by ring
    _ ≤ (face * (right - value)) * deriv (wall index) (right - value) ^ 2 := mul_le_mul_of_nonneg_right hright (sq_nonneg _)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left (wall_energy_bound hb hdiff index (sub_pos.mpr hv.2)) hf]
  have hs : (first + second - third) ^ 2 ≤ 3 * (first ^ 2 + second ^ 2 + third ^ 2) := by
    nlinarith only [sq_nonneg (first - second), sq_nonneg (first + third), sq_nonneg (second + third)]
  rw [heq]; unfold envelope
  linarith only [mul_le_mul_of_nonneg_left hs hw, hfirst, hsecond, hthird]

end Cartan.ChamberTrialClipEnergy
