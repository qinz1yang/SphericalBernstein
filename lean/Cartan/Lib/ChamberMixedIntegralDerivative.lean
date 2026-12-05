import Mathlib

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace Cartan.ChamberMixedIntegralDerivative

variable {Base : Type*} [MeasurableSpace Base] {measure : Measure Base}

theorem measurable_rate {curve : ℝ → Base → ℝ} {rate : Base → ℝ}
    (measurable : ∀ᶠ step in 𝓝 (0 : ℝ), AEStronglyMeasurable (curve step) measure)
    (derivative : ∀ᵐ point ∂measure, HasDerivAt (fun step => curve step point) (rate point) 0) :
    AEStronglyMeasurable rate measure := by
  classical
  let approx := fun step : ℝ => if AEStronglyMeasurable (curve step) measure then
    fun point => step⁻¹ * (curve step point - curve 0 point) else (0 : Base → ℝ)
  apply aestronglyMeasurable_of_tendsto_ae (𝓝[>] (0 : ℝ)) (f := approx)
  · intro step
    dsimp only [approx]
    split_ifs with good
    · exact (good.sub measurable.self_of_nhds).const_mul _
    · exact aestronglyMeasurable_zero
  · filter_upwards [derivative] with point deriv
    apply deriv.tendsto_slope_zero_right.congr'
    filter_upwards [measurable.filter_mono nhdsWithin_le_nhds] with step good
    simp [approx, good, smul_eq_mul]

theorem mixed_rate [IsFiniteMeasure measure] {window : Set ℝ} (around : window ∈ 𝓝 (0 : ℝ))
    (value flux : ℝ → ℝ → Base → ℝ) (mixed : ℝ → Base → ℝ) (bound : ℝ)
    (values : ∀ first ∈ window, ∀ second ∈ window, AEStronglyMeasurable (value first second) measure)
    (bounded : ∀ᵐ point ∂measure, ∀ first ∈ window, ∀ second ∈ window,
      ‖value first second point‖ ≤ bound ∧ ‖flux first second point‖ ≤ bound ∧ ‖mixed first point‖ ≤ bound)
    (firstRate : ∀ᵐ point ∂measure, ∀ first ∈ window, ∀ second ∈ window,
      HasDerivAt (fun step => value first step point) (flux first second point) second)
    (secondRate : ∀ᵐ point ∂measure, ∀ first ∈ window,
      HasDerivAt (fun step => flux step 0 point) (mixed first point) first) :
    (∀ first ∈ window, HasDerivAt (fun step => ∫ point, value first step point ∂measure)
      (∫ point, flux first 0 point ∂measure) 0) ∧ Integrable (mixed 0) measure ∧
      HasDerivAt (fun step => ∫ point, flux step 0 point ∂measure) (∫ point, mixed 0 point ∂measure) 0 := by
  have atZero := mem_of_mem_nhds around
  have near : ∀ᶠ step in 𝓝 (0 : ℝ), step ∈ window := around
  have firstMeas (first : ℝ) (inside : first ∈ window) : AEStronglyMeasurable (flux first 0) measure :=
    measurable_rate (near.mono fun step hs => values first inside step hs)
      (firstRate.mono fun _ deriv => deriv first inside 0 atZero)
  have one (first : ℝ) (inside : first ∈ window) :=
    hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := measure) (F := value first) (F' := flux first)
      (bound := fun _ => bound) around (near.mono fun step hs => values first inside step hs)
      (Integrable.of_bound (values first inside 0 atZero) bound
        (bounded.mono fun _ hb => (hb first inside 0 atZero).1)) (firstMeas first inside)
      (bounded.mono fun _ hb step hs => (hb first inside step hs).2.1) (integrable_const _)
      (firstRate.mono fun _ hd => hd first inside)
  refine ⟨fun first inside => (one first inside).2, ?_⟩
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := measure)
    (F := fun step => flux step 0) (F' := mixed) (bound := fun _ => bound) around (near.mono firstMeas)
    (one 0 atZero).1 (measurable_rate (near.mono firstMeas) (secondRate.mono fun _ hd => hd 0 atZero))
    (bounded.mono fun _ hb step hs => (hb step hs 0 atZero).2.2) (integrable_const _) secondRate

end Cartan.ChamberMixedIntegralDerivative
