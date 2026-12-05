import Cartan.Spec.spectral_signed_strip_trial_density
import Cartan.Lib.SignedStripClamp
import Cartan.Lib.StripLipschitzConvolution
import Cartan.Lib.StripEnergyDominated

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology ContDiff Convolution NNReal ENNReal
open Cartan.StripTrial Cartan.Spectral

namespace Cartan.Proof

private def width (n : ℕ) : ℝ := (1 / 8) / ((n : ℝ) + 1)

private theorem width_pos (n : ℕ) : 0 < width n := by unfold width; positivity

private def kernel (n : ℕ) : ContDiffBump (0 : Plane) :=
  ⟨width n / 2, width n, half_pos (width_pos n), half_lt_self (width_pos n)⟩

private theorem kernel_bound (n : ℕ) : (kernel n).rOut ≤ 1 / 8 :=
  div_le_self (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])

private theorem kernel_small : Tendsto (fun n => (kernel n).rOut) atTop (𝓝 0) := by
  simpa only [kernel, width, mul_one_div, mul_zero] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 8)

private theorem interior_eventually {height : Plane → ℝ} (seam : ∀ x, height (x, 0) = 0)
    (p : Plane) (hp : p ∈ stripInterior) :
    ∀ᶠ n in atTop, signed (kernel n) height =ᶠ[𝓝 p] average (kernel n) (extend height 1) := by
  filter_upwards [kernel_small.eventually_lt_const hp.2.1,
    kernel_small.eventually_lt_const (show 0 < (1 - p.2) / 3 by linarith [hp.2.2])] with n hlo hhi
  have hu : p.2 < 1 - 3 * (kernel n).rOut := by linarith
  filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hlo,
    (isOpen_lt continuous_snd continuous_const).mem_nhds hu] with q hq₁ hq₂
  exact signed_interior (kernel_bound n) seam q.1 q.2 hq₁.le (by linarith)

theorem spectral_signed_strip_trial_density : Cartan.Spec.spectral_signed_strip_trial_density := by
  intro height lip radius _ hlip seam tail tolerance positive
  let test (n : ℕ) := signed (kernel n) height
  let base := extend height 1
  have one_mem : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have baseLip : LipschitzWith lip base := extend_lipschitz hlip one_mem
  have agree : EqOn height base stripInterior := by
    intro p hp
    change height p = height (p.1, clip 1 p.2)
    rw [clip_id hp.2.1.le hp.2.2.le le_rfl]
  have extLip (n : ℕ) : LipschitzWith lip (extend height (1 - 2 * (kernel n).rOut)) :=
    extend_lipschitz hlip (cap_mem (kernel_bound n))
  have unsignedLip (n : ℕ) : LipschitzWith lip (unsigned (kernel n) height) :=
    (kernel n).lipschitz_normed_convolution (extLip n)
  have reflectLip : LipschitzWith 1 reflect := by
    unfold reflect
    simpa only [max_self, Pi.neg_apply] using
      LipschitzWith.prod_fst.prodMk (LipschitzWith.prod_snd (α := ℝ) (β := ℝ)).neg
  have testLip (n : ℕ) : LipschitzWith (lip + lip) (test n) := by
    have reflected : LipschitzWith lip (unsigned (kernel n) height ∘ reflect) := by
      simpa only [mul_one] using (unsignedLip n).comp reflectLip
    exact (unsignedLip n).sub reflected
  have smooth (n : ℕ) : ContDiff ℝ ∞ (test n) := by
    have mu : ContDiff ℝ ∞ (unsigned (kernel n) height) :=
      (kernel n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
        (kernel n).contDiff_normed (extLip n).continuous.locallyIntegrable
    exact mu.sub (mu.comp (contDiff_fst.prodMk contDiff_snd.neg))
  have value_limit (p : Plane) (hp : p ∈ stripInterior) :
      Tendsto (fun n => test n p) atTop (𝓝 (base p)) := by
    apply (ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume) kernel_small
      baseLip.continuous p).congr'
    filter_upwards [interior_eventually seam p hp] with n hn using hn.self_of_nhds.symm
  have ratio : ∀ᶠ n in atTop, (kernel n).rOut ≤ 2 * (kernel n).rIn :=
    Eventually.of_forall fun n => by change width n ≤ 2 * (width n / 2); linarith
  have deriv_limit : ∀ᵐ p ∂volume, p ∈ stripInterior →
      Tendsto (fun n => fderiv ℝ (test n) p) atTop (𝓝 (fderiv ℝ base p)) := by
    filter_upwards [ContDiffBump.ae_fderiv_normed_convolution_tendsto_of_lipschitz (μ := volume)
      kernel_small ratio baseLip] with p hp
    intro hin
    apply hp.congr'
    filter_upwards [interior_eventually seam p hin] with n hn using hn.fderiv_eq.symm
  have energy := stripEnergyError_tendsto_of_lipschitz (radius := radius + 1) agree baseLip testLip
    (fun x => by simp [base, StripTrial.extend, clip, seam])
    (fun n x => by simp [test, signed, reflect])
    (fun p hx => tail p.1 _ (by linarith) (clip_mem one_mem _))
    (fun n p hx => signed_radial (kernel_bound n) tail p.1 p.2 hx) value_limit deriv_limit
  obtain ⟨n, hn⟩ := (energy.eventually_lt_const (ENNReal.ofReal_pos.mpr positive)).exists
  exact ⟨test n, smooth n, signed_compact (kernel_bound n) seam tail,
    signed_radial (kernel_bound n) tail, signed_odd _ _,
    ⟨(kernel n).rOut, (kernel n).rOut_pos, (kernel_bound n).trans_lt (by norm_num),
      signed_collar (kernel_bound n) seam⟩, hn⟩

end Cartan.Proof
