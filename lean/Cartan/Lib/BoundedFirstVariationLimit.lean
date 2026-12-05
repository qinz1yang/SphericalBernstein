import Mathlib

noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ContDiff

namespace Cartan.BoundedFirstVariationLimit

theorem tendsto_integral_fderiv {Base Parameters : Type*} [MeasurableSpace Base] {measure : Measure Base}
    [IsFiniteMeasure measure] [NormedAddCommGroup Parameters] [NormedSpace ℝ Parameters]
    [FiniteDimensional ℝ Parameters] [MeasurableSpace Parameters] [BorelSpace Parameters]
    {density : Parameters → ℝ} (lip : LocallyLipschitz density) {jets : ℕ → Base → Parameters}
    {limit direction : Base → Parameters} (meas : ∀ index, AEMeasurable (jets index) measure)
    (dirMeas : AEMeasurable direction measure) {radius dirBound : ℝ}
    (bounded : ∀ᶠ index in atTop, ∀ᵐ point ∂measure, ‖jets index point‖ ≤ radius)
    (boundedDir : ∀ᵐ point ∂measure, ‖direction point‖ ≤ dirBound)
    (converge : ∀ᵐ point ∂measure, Tendsto (fun index => jets index point) atTop (𝓝 (limit point)))
    (regular : ∀ᵐ point ∂measure, ContDiffAt ℝ 1 density (limit point)) :
    Tendsto (fun index => ∫ point, fderiv ℝ density (jets index point) (direction point) ∂measure)
      atTop (𝓝 (∫ point, fderiv ℝ density (limit point) (direction point) ∂measure)) := by
  let support := closedBall (0 : Parameters) (radius + 1)
  obtain ⟨constant, estimate⟩ := lip.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall _ _ : IsCompact support)
  have evaluation : Continuous (fun pair : (Parameters →L[ℝ] ℝ) × Parameters => pair.1 pair.2) :=
    continuous_fst.clm_apply continuous_snd
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (constant : ℝ) * dirBound)
  · apply Eventually.of_forall
    intro index
    have df := (measurable_fderiv ℝ density).comp_aemeasurable (meas index)
    exact (evaluation.measurable.comp_aemeasurable (df.prodMk dirMeas)).aestronglyMeasurable
  · filter_upwards [bounded] with index hb
    filter_upwards [hb, boundedDir] with point hj hd
    have neighborhood : support ∈ 𝓝 (jets index point) := closedBall_mem_nhds_of_mem (by
      rw [mem_ball, dist_zero_right]; linarith)
    exact ((fderiv ℝ density (jets index point)).le_opNorm _).trans
      (mul_le_mul (norm_fderiv_le_of_lipschitzOn ℝ neighborhood estimate) hd (norm_nonneg _) constant.coe_nonneg)
  · exact integrable_const _
  · filter_upwards [converge, regular] with point pointwise smooth
    exact (evaluation.tendsto _).comp
      (((smooth.fderiv_right (m := 0) (by norm_num)).continuousAt.tendsto.comp pointwise).prodMk_nhds tendsto_const_nhds)

end Cartan.BoundedFirstVariationLimit
