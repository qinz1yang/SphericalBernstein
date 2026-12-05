import Cartan.Lib.EmbeddedPatchWeightedHausdorff
import Cartan.Lib.SchauderShortGraphPatchGeometry

noncomputable section

open Set Filter MeasureTheory Topology
open scoped ENNReal ContDiff

namespace Cartan.EulerPatchCarrierIntegral

open PhysicalSchauderAtlas PatchHausdorffArea

variable {dim amb : ℕ} {carrier : Set (Vec amb)} (patch : Patch dim amb carrier)

abbrev domain (dim : ℕ) := ball dim 2

theorem domain_subset : domain dim ⊆ ball dim 3 := Metric.ball_subset_ball (by norm_num)

def coord (point : Vec amb) := patch.project (point - patch.origin)

theorem coord_smooth : ContDiff ℝ 4 (coord patch) :=
  patch.project.contDiff.comp (contDiff_id.sub contDiff_const)

theorem chart_regular {point : Vec dim} (inside : point ∈ domain dim) :
    ContDiffAt ℝ 4 patch.chart point :=
  patch.regular.contDiffAt (Metric.isOpen_ball.mem_nhds (domain_subset inside))

theorem chart_rank {point : Vec dim} (inside : point ∈ domain dim) :
    Function.Injective (fderiv ℝ patch.chart point) := by
  have same : coord patch ∘ patch.chart =ᶠ[𝓝 point] id := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (domain_subset inside)] with site hs
    exact patch.leftInverse site hs
  have law := same.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ ((coord_smooth patch).differentiable (by decide) _)
    ((chart_regular patch inside).differentiableAt (by decide)), fderiv_id] at law
  exact Function.Injective.of_comp (f := fderiv ℝ (coord patch) (patch.chart point))
    (show Function.Injective ((fderiv ℝ (coord patch) (patch.chart point)).comp (fderiv ℝ patch.chart point))
      from law ▸ Function.injective_id)

theorem jac_pos {point : Vec dim} (inside : point ∈ domain dim) :
    0 < (fderiv ℝ patch.chart point).normDet :=
  lt_of_le_of_ne (LinearMap.normDet_nonneg _) (Ne.symm fun hz =>
    (LinearMap.normDet_eq_zero_iff_ker_ne_bot.mp hz) (LinearMap.ker_eq_bot.mpr (chart_rank patch inside)))

theorem center_density (normal : Vec amb → Vec amb) (point : Vec dim) :
    density patch.chart normal (point, 0, 0) = (fderiv ℝ patch.chart point).normDet := by
  rw [normDet_eq_areaElement]
  simp [density, Round.normalPoint, Axial.areaElement, Matrix.gram]
  rfl

def chartMeasure (dim : ℕ) (chart : Vec dim → Vec amb) : Measure (Vec dim) :=
  ((μH[(dim : ℝ)] : Measure (Vec dim)).restrict (domain dim)).withDensity
    (fun point => ENNReal.ofReal (fderiv ℝ chart point).normDet)

theorem chart_image_subset : patch.chart '' domain dim ⊆ carrier := by
  rintro _ ⟨site, inside, rfl⟩
  exact SchauderShortGraphPatchGeometry.chart_mem patch (domain_subset inside)

theorem chart_measurable : AEMeasurable patch.chart (chartMeasure dim patch.chart) :=
  ((patch.regular.continuousOn.mono domain_subset).aemeasurable Metric.isOpen_ball.measurableSet).mono_ac
    (withDensity_absolutelyContinuous _ _)

theorem chart_map : (chartMeasure dim patch.chart).map patch.chart =
    (μH[(dim : ℝ)] : Measure (Vec amb)).restrict (patch.chart '' domain dim) := by
  ext target ht
  have hc := patch.regular.continuousOn.mono domain_subset
  have hm : MeasurableSet (domain dim) := Metric.isOpen_ball.measurableSet
  have cut := EmbeddedPatchWeightedHausdorff.measurable_cut hm hc ht
  have pre : NullMeasurableSet (patch.chart ⁻¹' target) ((μH[(dim : ℝ)] : Measure (Vec dim)).restrict (domain dim)) :=
    (hc.aemeasurable hm).nullMeasurableSet_preimage ht
  rw [Measure.map_apply_of_aemeasurable (chart_measurable patch) ht, chartMeasure, withDensity_apply₀ _ pre,
    Measure.restrict_restrict₀ pre, Measure.restrict_apply ht, ← image_preimage_inter]
  exact (EmbeddedPatchWeightedHausdorff.chart_mass cut
    (fun site hs => (chart_regular patch hs.2).differentiableAt (by decide))
    (fun _ hs => chart_rank patch hs.2)
    ((SchauderShortGraphPatchGeometry.chart_inj patch).mono (inter_subset_right.trans domain_subset))).symm

theorem carrier_integral {weight : Vec amb → ℝ} (meas : MeasurableSet carrier) (hc : Continuous weight)
    (outside : ∀ point ∈ carrier, point ∉ patch.chart '' domain dim → weight point = 0) :
    (∫ point in carrier, weight point ∂μH[(dim : ℝ)]) = (normalization dim : ℝ) *
      ∫ site in domain dim, (fderiv ℝ patch.chart site).normDet * weight (patch.chart site) := by
  have hm : MeasurableSet (domain dim) := Metric.isOpen_ball.measurableSet
  have jacCont : ContinuousOn (fun point => ENNReal.ofReal (fderiv ℝ patch.chart point).normDet) (domain dim) :=
    fun point hp => (ENNReal.continuous_ofReal.continuousAt.comp (continuous_normDet.continuousAt.comp
      ((chart_regular patch hp).continuousAt_fderiv (by decide)))).continuousWithinAt
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero meas (chart_image_subset patch)
    (fun point h => outside point h.1 h.2), ← chart_map patch, integral_map (chart_measurable patch) hc.aestronglyMeasurable,
    chartMeasure, integral_withDensity_eq_integral_toReal_smul₀ (jacCont.aemeasurable hm)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (LinearMap.normDet_nonneg _), smul_eq_mul]
  rw [show (μH[(dim : ℝ)] : Measure (Vec dim)) = normalization dim • volume from Measure.isAddLeftInvariant_eq_smul _ _,
    Measure.restrict_smul, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]

theorem eq_zero_on_chart {field : Vec amb → ℝ} (reg : Continuous field)
    (zero : ∀ᵐ point ∂(μH[(dim : ℝ)] : Measure (Vec amb)).restrict carrier, field point = 0) :
    EqOn (field ∘ patch.chart) 0 (domain dim) := by
  have hm : MeasurableSet (domain dim) := Metric.isOpen_ball.measurableSet
  have jacCont : ContinuousOn (fun point => ENNReal.ofReal (fderiv ℝ patch.chart point).normDet) (domain dim) :=
    fun point hp => (ENNReal.continuous_ofReal.continuousAt.comp (continuous_normDet.continuousAt.comp
      ((chart_regular patch hp).continuousAt_fderiv (by decide)))).continuousWithinAt
  have onImage : ∀ᵐ point ∂(chartMeasure dim patch.chart).map patch.chart, field point = 0 := by
    rw [chart_map]
    exact ae_mono (Measure.restrict_mono (chart_image_subset patch) le_rfl) zero
  have pull := (ae_map_iff (chart_measurable patch) (p := fun point => field point = 0)
    (isClosed_eq reg continuous_const).measurableSet).mp onImage
  rw [chartMeasure, ae_withDensity_iff' (jacCont.aemeasurable hm)] at pull
  haveI : (μH[(dim : ℝ)] : Measure (Vec dim)).IsOpenPosMeasure := by
    rw [← finrank_euclideanSpace_fin (𝕜 := ℝ) (n := dim)]
    infer_instance
  apply Measure.eqOn_open_of_ae_eq (μ := (μH[(dim : ℝ)] : Measure (Vec dim))) _ Metric.isOpen_ball
    (reg.comp_continuousOn (patch.regular.continuousOn.mono domain_subset)) continuousOn_const
  filter_upwards [pull, ae_restrict_mem (μ := (μH[(dim : ℝ)] : Measure (Vec dim))) hm] with site hz hs
  exact hz (ENNReal.ofReal_ne_zero_iff.mpr (jac_pos patch hs))

end Cartan.EulerPatchCarrierIntegral
