import Mathlib

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace Cartan.CompactNormWeightedVariation

variable {Base Fiber : Type*} [NormedAddCommGroup Base] [NormedSpace ℝ Base]
  [MeasurableSpace Base] [BorelSpace Base]
  [NormedAddCommGroup Fiber] [InnerProductSpace ℝ Fiber]

theorem hasDerivAt_integral {measure : Measure Base} [IsFiniteMeasureOnCompacts measure]
    {domain compactSet : Set Base} (meas : MeasurableSet domain) (compact : IsCompact compactSet)
    (inside : domain ⊆ compactSet) {field : ℝ × Base → Fiber} {weight : ℝ × Base → ℝ}
    (regular : ContDiff ℝ 1 field) (weightReg : ContDiff ℝ 1 weight) {time : ℝ}
    (nonzero : ∀ᵐ point ∂measure.restrict domain, field (time, point) ≠ 0) :
    HasDerivAt (fun step => ∫ point in domain, ‖field (step, point)‖ * weight (step, point) ∂measure)
      (∫ point in domain, deriv (fun step => ‖field (step, point)‖ * weight (step, point)) time ∂measure) time := by
  let density (pair : ℝ × Base) := ‖field pair‖ * weight pair
  have multiplication : ContDiff ℝ 1 (fun pair : ℝ × ℝ => pair.1 * pair.2) := by fun_prop
  have lip : LocallyLipschitz density := multiplication.locallyLipschitz.comp
    ((lipschitzWith_one_norm.locallyLipschitz.comp regular.locallyLipschitz).prodMk weightReg.locallyLipschitz)
  let segment := Icc (time - 1) (time + 1)
  obtain ⟨bound, boundLip⟩ := lip.locallyLipschitzOn.exists_lipschitzOnWith_of_compact (isCompact_Icc.prod compact :
    IsCompact (segment ×ˢ compactSet))
  have cont (step : ℝ) : Continuous fun point => density (step, point) :=
    lip.continuous.comp (continuous_const.prodMk continuous_id)
  have integrable (step : ℝ) : IntegrableOn (fun point => density (step, point)) domain measure :=
    ((cont step).continuousOn.integrableOn_compact compact).mono_set inside
  have derivMeas := measurable_deriv_with_param (f := fun point step => density (step, point))
    (lip.continuous.comp continuous_swap)
  have boundInt : IntegrableOn (fun _ : Base => (bound : ℝ)) domain measure :=
    (continuousOn_const.integrableOn_compact compact).mono_set inside
  apply (hasDerivAt_integral_of_dominated_loc_of_lip (F := fun step point => density (step, point))
    (bound := fun _ => (bound : ℝ)) (s := segment) (Icc_mem_nhds (by linarith) (by linarith))
    (.of_forall fun step => (cont step).aestronglyMeasurable) (integrable time)
    ((derivMeas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable) ?_ boundInt ?_).2
  · filter_upwards [ae_restrict_mem (μ := measure) meas] with point member
    rw [Real.nnabs_coe]
    intro first firstMem second secondMem
    simpa [Prod.edist_eq] using boundLip (show (first, point) ∈ segment ×ˢ compactSet from ⟨firstMem, inside member⟩)
      (show (second, point) ∈ segment ×ˢ compactSet from ⟨secondMem, inside member⟩)
  · filter_upwards [nonzero] with point hn
    have line : DifferentiableAt ℝ (fun step : ℝ => (step, point)) time := by fun_prop
    exact ((((regular.differentiable (by norm_num) _).comp time line).norm ℝ hn).mul
      ((weightReg.differentiable (by norm_num) _).comp time line)).hasDerivAt

end Cartan.CompactNormWeightedVariation
