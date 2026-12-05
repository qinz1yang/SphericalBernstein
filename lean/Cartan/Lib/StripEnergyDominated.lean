import Cartan.Lib.SpectralStripEnergy
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

noncomputable section

open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal

namespace Cartan.Spectral

abbrev stripInterior : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1

private theorem interior_open : IsOpen stripInterior := isOpen_univ.prod isOpen_Ioo

private def errorDensity (base test : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 - p.2) * ((base p - test p) ^ 2 + ‖fderiv ℝ base p - fderiv ℝ test p‖ ^ 2))

private theorem interior_energy {height base : ℝ × ℝ → ℝ}
    (agree : EqOn height base stripInterior) (test : ℝ × ℝ → ℝ) :
    stripEnergyError height test = ∫⁻ p in stripInterior, errorDensity base test p := by
  have sets : stripInterior =ᵐ[volume] (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 :=
    Measure.set_prod_ae_eq (Filter.EventuallyEq.rfl : (univ : Set ℝ) =ᵐ[volume] univ) Ioo_ae_eq_Icc
  change (∫⁻ p in (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1, errorDensity height test p) = _
  rw [← setLIntegral_congr sets]
  apply setLIntegral_congr_fun interior_open.measurableSet
  intro p hp
  have he : height =ᶠ[𝓝 p] base := by
    filter_upwards [interior_open.mem_nhds hp] with q hq using agree hq
  simp only [errorDensity, he.self_of_nhds, he.fderiv_eq]

private theorem seam_bound {height : ℝ × ℝ → ℝ} {lip : ℝ≥0} (hlip : LipschitzWith lip height)
    (seam : ∀ x, height (x, 0) = 0) {p : ℝ × ℝ} (hp : p ∈ stripInterior) : ‖height p‖ ≤ lip := by
  have hh := hlip.norm_sub_le p (p.1, 0)
  rw [seam, sub_zero] at hh
  have hnorm : ‖p - (p.1, 0)‖ ≤ 1 := by
    simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero, sub_zero,
      Real.norm_eq_abs, max_le_iff]
    exact ⟨zero_le_one, (abs_of_pos hp.2.1).trans_le hp.2.2.le⟩
  exact hh.trans ((mul_le_mul_of_nonneg_left hnorm lip.coe_nonneg).trans_eq (mul_one _))

private theorem zero_near_tail {height : ℝ × ℝ → ℝ} {radius : ℝ}
    (tail : ∀ p : ℝ × ℝ, radius ≤ |p.1| → height p = 0) {p : ℝ × ℝ} (hp : radius < |p.1|) :
    height =ᶠ[𝓝 p] fun _ => 0 := by
  filter_upwards [(isOpen_lt continuous_const continuous_fst.abs).mem_nhds hp] with q hq
  exact tail q hq.le

theorem stripEnergyError_tendsto_of_lipschitz {height base : ℝ × ℝ → ℝ} {test : ℕ → ℝ × ℝ → ℝ}
    {baseLip testLip : ℝ≥0} {radius : ℝ} (agree : EqOn height base stripInterior)
    (base_lip : LipschitzWith baseLip base) (test_lip : ∀ n, LipschitzWith testLip (test n))
    (base_seam : ∀ x, base (x, 0) = 0) (test_seam : ∀ n x, test n (x, 0) = 0)
    (base_tail : ∀ p : ℝ × ℝ, radius ≤ |p.1| → base p = 0)
    (test_tail : ∀ n (p : ℝ × ℝ), radius ≤ |p.1| → test n p = 0)
    (values : ∀ p ∈ stripInterior, Tendsto (fun n => test n p) atTop (𝓝 (base p)))
    (derivatives : ∀ᵐ p ∂volume, p ∈ stripInterior →
      Tendsto (fun n => fderiv ℝ (test n) p) atTop (𝓝 (fderiv ℝ base p))) :
    Tendsto (fun n => stripEnergyError height (test n)) atTop (𝓝 0) := by
  classical
  let window := Icc (-radius) radius ×ˢ Icc (0 : ℝ) 1
  have hw : IsCompact window := isCompact_Icc.prod isCompact_Icc
  let size : ℝ := (baseLip : ℝ) + (testLip : ℝ)
  let bound := window.indicator (fun _ => ENNReal.ofReal (size ^ 2 + size ^ 2))
  have measurable (n : ℕ) : Measurable (errorDensity base (test n)) := by
    unfold errorDensity
    apply ENNReal.measurable_ofReal.comp
    apply (measurable_const.sub measurable_snd).mul
    exact ((base_lip.continuous.measurable.sub (test_lip n).continuous.measurable).pow_const 2).add
      (((measurable_fderiv ℝ base).sub (measurable_fderiv ℝ (test n))).norm.pow_const 2)
  have major (n : ℕ) : errorDensity base (test n) ≤ᵐ[volume.restrict stripInterior] bound := by
    filter_upwards [ae_restrict_mem interior_open.measurableSet] with p hp
    by_cases hin : p ∈ window
    · rw [show bound p = ENNReal.ofReal (size ^ 2 + size ^ 2) from indicator_of_mem hin _]
      apply ENNReal.ofReal_le_ofReal
      have hv : |base p - test n p| ≤ size := (norm_sub_le _ _).trans
        (add_le_add (seam_bound base_lip base_seam hp) (seam_bound (test_lip n) (test_seam n) hp))
      have hd : ‖fderiv ℝ base p - fderiv ℝ (test n) p‖ ≤ size := (norm_sub_le _ _).trans
        (add_le_add (norm_fderiv_le_of_lipschitz ℝ base_lip) (norm_fderiv_le_of_lipschitz ℝ (test_lip n)))
      apply le_trans (mul_le_of_le_one_left (by positivity) (show 1 - p.2 ≤ 1 by linarith [hp.2.1]))
      apply add_le_add _ (pow_le_pow_left₀ (norm_nonneg _) hd 2)
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hv 2
    · have hout : radius < |p.1| := by
        by_contra! ha
        exact hin ⟨abs_le.mp ha, ⟨hp.2.1.le, hp.2.2.le⟩⟩
      have hb := zero_near_tail base_tail hout
      have ht := zero_near_tail (test_tail n) hout
      simp [errorDensity, hb.self_of_nhds, ht.self_of_nhds, hb.fderiv_eq, ht.fderiv_eq]
  have finite : ∫⁻ p in stripInterior, bound p ≠ ⊤ := by
    dsimp only [bound]
    rw [lintegral_indicator hw.measurableSet, setLIntegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top hw.measure_ne_top (Measure.restrict_le_self (s := stripInterior) window))
  have limits : ∀ᵐ p ∂volume.restrict stripInterior,
      Tendsto (fun n => errorDensity base (test n) p) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_of_ae derivatives, ae_restrict_mem interior_open.measurableSet] with p hd hp
    have hv := ((values p hp).const_sub (base p)).pow 2
    have hder := ((hd hp).const_sub (fderiv ℝ base p)).norm.pow 2
    simpa [errorDensity, Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto _).comp ((hv.add hder).const_mul (1 - p.2))
  simp_rw [interior_energy agree]
  simpa using tendsto_lintegral_of_dominated_convergence (f := fun _ => 0) bound measurable major finite limits

end Cartan.Spectral
