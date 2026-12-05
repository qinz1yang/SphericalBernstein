import Cartan.Defs
import Cartan.Lib.ChamberTrialCutoff

noncomputable section

open Filter Set Real MeasureTheory
open scoped Topology ContDiff

namespace Cartan.PhysicalTrialRadialSmoothing

open ChamberTrialCutoff

def ramp (index : ℕ) (value : ℝ) := value * smoothTransition (width index * value)

theorem ramp_smooth (index : ℕ) : ContDiff ℝ ∞ (ramp index) :=
  contDiff_id.mul (smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id))

theorem ramp_bound (index : ℕ) (value : ℝ) : |ramp index value| ≤ |value| := by
  simpa [ramp, abs_mul, abs_of_nonneg (smoothTransition.nonneg _)] using
    mul_le_mul_of_nonneg_left (smoothTransition.le_one (width index * value)) (abs_nonneg value)

theorem ramp_deriv_bound {bound : ℝ} (hb : 0 ≤ bound)
    (hdiff : ∀ arg, |deriv smoothTransition arg| ≤ bound) (index : ℕ) (value : ℝ) :
    |deriv (ramp index) value| ≤ 1 + bound := by
  let arg := width index * value
  have hder : deriv (ramp index) value = smoothTransition arg + arg * deriv smoothTransition arg := by
    have hh := (hasDerivAt_id value).mul
      (((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero).differentiableAt.hasDerivAt.comp
        value ((hasDerivAt_id value).const_mul (width index)))
    change deriv (id * smoothTransition ∘ fun arg : ℝ => width index * id arg) value = _
    rw [hh.deriv]
    dsimp [arg]
    ring
  rw [hder]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · simpa [abs_of_nonneg (smoothTransition.nonneg _)] using smoothTransition.le_one arg
  · by_cases hm : arg ∈ Icc (0 : ℝ) 1
    · rw [abs_mul, abs_of_nonneg hm.1]
      simpa using mul_le_mul hm.2 (hdiff arg) (abs_nonneg _) zero_le_one
    · simpa [transition_deriv_zero hm] using hb

theorem ramp_eventually {value : ℝ} (hne : value ≠ 0) :
    ∀ᶠ index : ℕ in atTop, ramp index =ᶠ[𝓝 value] fun arg => max 0 arg := by
  rcases lt_or_gt_of_ne hne with hn | hp
  · exact Eventually.of_forall fun index => (gt_mem_nhds hn).mono fun arg ha => by
      simp [ramp, smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (width_pos index).le ha.le), max_eq_left ha.le]
  · filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (1 / value)] with index hi
    have hw : 1 < width index * value := by
      have := (div_lt_iff₀ hp).mp hi
      unfold width
      linarith
    have hm : ContinuousAt (fun arg : ℝ => width index * arg) value := by fun_prop
    filter_upwards [lt_mem_nhds hp, hm.eventually (lt_mem_nhds hw)] with arg ha hlarge
    simp [ramp, smoothTransition.one_of_one_le hlarge.le, max_eq_right ha.le]

def hat (value : ℝ) := max 0 (1 - |value|)

theorem hat_eq (value : ℝ) : hat value = max 0 (value + 1) - 2 * max 0 value + max 0 (value - 1) := by
  unfold hat
  rw [abs, max_def]
  repeat' rw [max_def]
  split_ifs <;> linarith

def smoothHat (index : ℕ) (value : ℝ) := ramp index (value + 1) - 2 * ramp index value + ramp index (value - 1)

theorem smoothHat_smooth (index : ℕ) : ContDiff ℝ ∞ (smoothHat index) := by
  exact (((ramp_smooth index).comp (contDiff_id.add contDiff_const)).sub
    (contDiff_const.mul (ramp_smooth index))).add ((ramp_smooth index).comp (contDiff_id.sub contDiff_const))

theorem smoothHat_eventually {value : ℝ} (hm : value + 1 ≠ 0) (hz : value ≠ 0) (hp : value - 1 ≠ 0) :
    ∀ᶠ index : ℕ in atTop, smoothHat index =ᶠ[𝓝 value] hat := by
  filter_upwards [ramp_eventually hm, ramp_eventually hz, ramp_eventually hp] with index neg zero pos
  have hm' : ContinuousAt (fun arg : ℝ => arg + 1) value := by fun_prop
  have hp' : ContinuousAt (fun arg : ℝ => arg - 1) value := by fun_prop
  filter_upwards [hm'.eventually neg, zero, hp'.eventually pos] with arg hn hz hp
  simp only [smoothHat, hat_eq, hn, hz, hp]

theorem smoothHat_bounds {bound : ℝ} (hb : 0 ≤ bound) (hdiff : ∀ arg, |deriv smoothTransition arg| ≤ bound)
    (index : ℕ) {value : ℝ} (hv : |value| ≤ 16) :
    |smoothHat index value| ≤ 66 ∧ |deriv (smoothHat index) value| ≤ 4 * (1 + bound) := by
  have hdiff' := (ramp_smooth index).differentiable (by decide)
  constructor
  · unfold smoothHat
    have hsub := abs_sub (ramp index (value + 1)) (2 * ramp index value)
    have hadd := abs_add_le (ramp index (value + 1) - 2 * ramp index value) (ramp index (value - 1))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsub
    linarith [ramp_bound index (value + 1), ramp_bound index value, ramp_bound index (value - 1),
      abs_add_le value 1, abs_sub value 1, (abs_one : |(1 : ℝ)| = 1)]
  · have hm := (hdiff' (value + 1)).hasDerivAt.comp value ((hasDerivAt_id value).add_const 1)
    have hp := (hdiff' (value - 1)).hasDerivAt.comp value ((hasDerivAt_id value).sub_const 1)
    have eqder := ((hm.sub ((hdiff' value).hasDerivAt.const_mul 2)).add hp).deriv
    change |deriv (fun arg => ramp index (arg + 1) - 2 * ramp index arg + ramp index (arg - 1)) value| ≤ _
    rw [show deriv (fun arg => ramp index (arg + 1) - 2 * ramp index arg + ramp index (arg - 1)) value = _ from eqder]
    simp only [mul_one]
    apply (abs_add_le _ _).trans
    have hh := abs_sub (deriv (ramp index) (value + 1)) (2 * deriv (ramp index) value)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hh
    linarith [ramp_deriv_bound hb hdiff index (value + 1), ramp_deriv_bound hb hdiff index value,
      ramp_deriv_bound hb hdiff index (value - 1)]

def coordinate (scale beta : ℝ) := 16 * native scale (sin beta ^ 2)

theorem stretch_pos {scale : ℝ} (hs : 0 < scale) (beta : ℝ) : 0 < stretch scale (sin beta ^ 2) := by
  have hle : sin beta ^ 2 ≤ 1 := by nlinarith [sin_sq_add_cos_sq beta, sq_nonneg (cos beta)]
  by_cases hz : sin beta ^ 2 = 1
  · simp [stretch, hz]
  · unfold stretch
    nlinarith [mul_pos hs (sub_pos.mpr (lt_of_le_of_ne hle hz)), sq_nonneg (sin beta)]

theorem coordinate_smooth {scale : ℝ} (hs : 0 < scale) : ContDiff ℝ ∞ (coordinate scale) := by
  unfold coordinate native stretch
  exact contDiff_const.mul ((Real.contDiff_sin.pow _).div (contDiff_const.add
    (contDiff_const.mul (Real.contDiff_sin.pow _))) fun beta => (stretch_pos hs beta).ne')

theorem coordinate_mem {scale : ℝ} (hs : 0 < scale) (beta : ℝ) : coordinate scale beta ∈ Icc (0 : ℝ) 16 := by
  have hd := stretch_pos hs beta
  have hle : sin beta ^ 2 ≤ 1 := by nlinarith [sin_sq_add_cos_sq beta, sq_nonneg (cos beta)]
  have hdiv : sin beta ^ 2 / stretch scale (sin beta ^ 2) ≤ 1 := by
    rw [div_le_iff₀ hd, one_mul]
    unfold stretch
    nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hle)]
  unfold coordinate native
  exact ⟨by positivity, by linarith⟩

theorem coordinate_strictMono {scale : ℝ} (hs : 0 < scale) :
    StrictMonoOn (coordinate scale) (Ioo 0 (π / 2)) := by
  intro first hf second hg hlt
  have hpi := Real.pi_pos
  have hsin := Real.strictMonoOn_sin (show first ∈ Icc (-(π / 2)) (π / 2) from ⟨by linarith [hf.1], hf.2.le⟩)
    (show second ∈ Icc (-(π / 2)) (π / 2) from ⟨by linarith [hg.1], hg.2.le⟩) hlt
  have hpos := sin_pos_of_pos_of_lt_pi hf.1 (by linarith [hf.2])
  have hsq : sin first ^ 2 < sin second ^ 2 := by nlinarith [sq_nonneg (sin second - sin first), mul_pos hpos (sub_pos.mpr hsin)]
  unfold coordinate native
  apply mul_lt_mul_of_pos_left _ (by norm_num)
  rw [div_lt_div_iff₀ (stretch_pos hs first) (stretch_pos hs second)]
  unfold stretch
  nlinarith only [mul_lt_mul_of_pos_left hsq hs]

end Cartan.PhysicalTrialRadialSmoothing
