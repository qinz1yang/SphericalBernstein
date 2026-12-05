import Cartan.Lib.ChordGaussianSurfaceMass
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology
open Cartan.PhysicalChordGauge Cartan.ChordGaussianSurfaceMass

namespace Cartan.ChordGaussianOffDiagonal

theorem peak_exp_tendsto (half : ℕ) {gap : ℝ} (hg : 0 < gap) :
    Tendsto (fun scale : ℝ => peak half scale * Real.exp (-gap ^ 2 / (4 * scale)))
      (𝓝[>] 0) (𝓝 0) := by
  have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (half : ℝ) (gap ^ 2 / 4)
    (by positivity)).comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  have mulLim := hlim.const_mul ((4 * Real.pi) ^ half)⁻¹
  rw [mul_zero] at mulLim
  apply mulLim.congr'
  filter_upwards with scale
  simp only [Function.comp_apply, Real.rpow_natCast, peak, mul_pow, one_div, mul_inv_rev, inv_pow]
  ring_nf

theorem tail_tendsto {amb half : ℕ} {surface region : Set (Vec amb)} (charts : ClosedCharts half surface)
    {anchor : Vec amb} (hreg : region ∈ 𝓝[surface] anchor) (hmeas : MeasurableSet region)
    {density : Vec amb → ℝ} (hc : ContinuousOn density surface) (hn : ∀ point ∈ surface, 0 ≤ density point) :
    Tendsto (fun scale : ℝ => ∫ point in regionᶜ, density point * kernel half anchor point scale
      ∂areaMeasure half surface) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨hood, hhood, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hreg
  obtain ⟨gap, hg, hball⟩ := Metric.mem_nhds_iff.mp hhood
  let μ := (areaMeasure half surface).restrict regionᶜ
  have hspos : ∀ᵐ point ∂μ, point ∈ surface := ae_restrict_of_ae (ae_mem_surface charts)
  have hout : ∀ᵐ point ∂μ, point ∈ regionᶜ := ae_restrict_mem hmeas.compl
  have hlim := (peak_exp_tendsto half hg).mul_const (∫ point, density point ∂μ)
  rw [zero_mul] at hlim
  apply squeeze_zero' _ _ hlim
  · filter_upwards [self_mem_nhdsWithin] with scale (hs : 0 < scale)
    apply integral_nonneg_of_ae
    filter_upwards [hspos] with point hp
    exact mul_nonneg (hn point hp) (by unfold kernel peak; positivity)
  · filter_upwards [self_mem_nhdsWithin] with scale (hs : 0 < scale)
    rw [← integral_const_mul]
    apply integral_mono_of_nonneg
    · filter_upwards [hspos] with point hp
      exact mul_nonneg (hn point hp) (by unfold kernel peak; positivity)
    · exact (integrable_surface charts hc).restrict.const_mul _
    · filter_upwards [hspos, hout] with point hp hr
      have hd : gap ≤ ‖point - anchor‖ := by
        by_contra! bad
        exact hr (hsub ⟨hball (by simpa [dist_eq_norm] using bad), hp⟩)
      have hk : kernel half anchor point scale ≤ peak half scale * Real.exp (-gap ^ 2 / (4 * scale)) := by
        unfold kernel
        apply mul_le_mul_of_nonneg_left _ (by unfold peak; positivity)
        apply Real.exp_le_exp.mpr
        exact div_le_div_of_nonneg_right (neg_le_neg (pow_le_pow_left₀ hg.le hd 2)) (by positivity)
      simpa [mul_comm] using mul_le_mul_of_nonneg_left hk (hn point hp)

end Cartan.ChordGaussianOffDiagonal
