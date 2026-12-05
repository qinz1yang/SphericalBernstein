import Cartan.Lib.EmbeddedPatchWeightedHausdorff
import Cartan.Lib.PatchHausdorffGramDensity

noncomputable section

open Set Function MeasureTheory Filter
open scoped ENNReal ContDiff

namespace Cartan.IntrinsicChartAreaIntegral

theorem real_weighted_chart {dim amb : ℕ} {chart : Vec dim → Vec amb} {piece : Set (Vec dim)}
    (meas : MeasurableSet piece) (smooth : ∀ coord ∈ piece, ContDiffAt ℝ 1 chart coord)
    (rank : ∀ coord ∈ piece, Injective (fderiv ℝ chart coord)) (inj : InjOn chart piece)
    {weight : Vec amb → ℝ} (regular : ContinuousOn weight (chart '' piece))
    (positive : ∀ point, 0 ≤ weight point) :
    (∫ point in chart '' piece, weight point ∂μH[(dim : ℝ)]) =
      (PatchHausdorffArea.normalization dim : ℝ) *
        ∫ coord in piece, (fderiv ℝ chart coord).normDet * weight (chart coord) := by
  have chartCont : ContinuousOn chart piece := fun coord hc => (smooth coord hc).continuousAt.continuousWithinAt
  have imageMeas := meas.image_of_continuousOn_injOn chartCont inj
  have jacCont : ContinuousOn (fun coord => (fderiv ℝ chart coord).normDet) piece := fun coord hc =>
    (PatchHausdorffArea.continuous_normDet.continuousAt.comp ((smooth coord hc).continuousAt_fderiv (by decide))).continuousWithinAt
  have productCont := jacCont.mul (regular.comp chartCont (mapsTo_image _ _))
  have productNonneg (coord) := mul_nonneg (fderiv ℝ chart coord).normDet_nonneg (positive (chart coord))
  have area := EmbeddedPatchWeightedHausdorff.weighted_chart meas smooth rank inj
    (ENNReal.continuous_ofReal.comp_continuousOn regular)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ positive) (regular.aestronglyMeasurable imageMeas),
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ productNonneg) (productCont.aestronglyMeasurable meas)]
  change (∫⁻ point in chart '' piece, (ENNReal.ofReal ∘ weight) point ∂μH[(dim : ℝ)]).toReal = _
  rw [area, show (μH[(dim : ℝ)] : Measure (Vec dim)) = PatchHausdorffArea.normalization dim • volume
    from Measure.isAddLeftInvariant_eq_smul _ _, Measure.restrict_smul, lintegral_smul_measure]
  simp only [ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
    comp_apply, ENNReal.ofReal_mul (fderiv ℝ chart _).normDet_nonneg]

theorem finite_cover_integral_le {Point Index : Type*} [MeasurableSpace Point] [Fintype Index]
    {measure : Measure Point} (pieces : Index → Set Point) {weight : Point → ℝ}
    (nonnegative : ∀ point, 0 ≤ weight point) (finiteIntegral : IntegrableOn weight (⋃ index, pieces index) measure) :
    (∫ point in ⋃ index, pieces index, weight point ∂measure) ≤
      ∑ index, ∫ point in pieces index, weight point ∂measure := by
  have positive (piece : Set Point) : 0 ≤ ∫ point in piece, weight point ∂measure := integral_nonneg nonnegative
  have localIntegral (index : Index) := finiteIntegral.mono_set (subset_iUnion pieces index)
  apply (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun index _ => positive (pieces index))).mp
  rw [ofReal_integral_eq_lintegral_ofReal finiteIntegral (ae_of_all _ nonnegative),
    ENNReal.ofReal_sum_of_nonneg fun index _ => positive (pieces index)]
  simpa only [tsum_fintype, ofReal_integral_eq_lintegral_ofReal (localIntegral _) (ae_of_all _ nonnegative)]
    using lintegral_iUnion_le (μ := measure) pieces (fun point => ENNReal.ofReal (weight point))

end Cartan.IntrinsicChartAreaIntegral
