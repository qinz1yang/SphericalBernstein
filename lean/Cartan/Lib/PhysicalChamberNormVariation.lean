import Cartan.Lib.PhysicalChamberForms

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Cartan.PhysicalChamberNormVariation

open PhysicalChamberForms

abbrev Site := ℝ × ℝ

def rectangle : Set Site := Icc 0 (Real.pi / 2) ×ˢ Icc 0 (Real.pi / 6)

theorem compact_rectangle : IsCompact rectangle := isCompact_Icc.prod isCompact_Icc

theorem chamber_subset_rectangle : chamber ⊆ rectangle := Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self

theorem measurable_chamber : MeasurableSet chamber := measurableSet_Ioo.prod measurableSet_Ioo

local notation "μ" => (volume.restrict chamber : Measure Site)

private instance : IsFiniteMeasure μ := ⟨by
  rw [Measure.restrict_apply_univ]
  exact (measure_mono chamber_subset_rectangle).trans_lt compact_rectangle.measure_lt_top⟩

theorem chamberIntegral_of_extension {field : Field ℝ} {extension : Site → ℝ}
    (regular : Continuous extension) (agrees : ∀ site ∈ chamber, field site.1 site.2 = extension site) :
    chamberIntegral field = ∫ site, extension site ∂μ := by
  have finite : IntegrableOn extension chamber := (regular.continuousOn.integrableOn_compact compact_rectangle).mono_set chamber_subset_rectangle
  change _ = ∫ site in (Ioo (0 : ℝ) (Real.pi / 2)) ×ˢ Ioo 0 (Real.pi / 6), extension site ∂volume.prod volume
  rw [setIntegral_prod extension finite, chamberIntegral, intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro beta hbeta
  dsimp only
  rw [intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun label hlabel => agrees (beta, label) ⟨hbeta, hlabel⟩

variable {space : Type*} [NormedAddCommGroup space] [InnerProductSpace ℝ space]

def normSlope (value speed : space) : ℝ := fderiv ℝ (norm : space → ℝ) value speed

theorem normSlope_bound (value speed : space) : ‖normSlope value speed‖ ≤ ‖speed‖ := by
  have bound := norm_fderiv_le_of_lipschitz ℝ (x₀ := value) (lipschitzWith_one_norm (E := space))
  exact ((fderiv ℝ (norm : space → ℝ) value).le_opNorm speed).trans <|
    by simpa using mul_le_mul_of_nonneg_right bound (norm_nonneg speed)

theorem continuousAt_normSlope {value speed : space} (nonzero : value ≠ 0) :
    ContinuousAt (fun pair : space × space => normSlope pair.1 pair.2) (value, speed) := by
  have smooth : ContDiffAt ℝ 1 (norm : space → ℝ) value := contDiffAt_norm ℝ nonzero
  exact ((smooth.continuousAt_fderiv (by decide)).comp continuousAt_fst).clm_apply continuousAt_snd

private theorem measurableSlope {value speed : Site → space} (hv : Continuous value) (hs : Continuous speed)
    (nonzero : ∀ site ∈ chamber, value site ≠ 0) :
    AEStronglyMeasurable (fun site => normSlope (value site) (speed site)) μ := by
  apply ContinuousOn.aestronglyMeasurable _ measurable_chamber
  intro site member
  exact ((continuousAt_normSlope (speed := speed site) (nonzero site member)).comp (f := fun point => (value point, speed point))
    (hv.continuousAt.prodMk hs.continuousAt)).continuousWithinAt

theorem continuous_integral_normSlope {param : Type*} [TopologicalSpace param] [FirstCountableTopology param]
    {value speed : param × Site → space} (hv : Continuous value) (hs : Continuous speed)
    (nonzero : ∀ arg site, site ∈ chamber → value (arg, site) ≠ 0) :
    Continuous fun arg => ∫ site, normSlope (value (arg, site)) (speed (arg, site)) ∂μ := by
  apply continuous_iff_continuousAt.mpr
  intro arg
  obtain ⟨bound, hbound⟩ := compact_rectangle.exists_bound_of_continuousOn
    ((hs.comp (continuous_const.prodMk continuous_id) : Continuous (fun site => speed (arg, site))).continuousOn)
  have localBound : ∀ᶠ next in 𝓝 arg, ∀ site ∈ rectangle, ‖speed (next, site)‖ < bound + 1 := by
    apply compact_rectangle.eventually_forall_of_forall_eventually
    intro site member
    exact hs.norm.continuousAt.eventually_lt continuousAt_const ((hbound site member).trans_lt (lt_add_one _))
  apply MeasureTheory.continuousAt_of_dominated (bound := fun _ => bound + 1)
  · exact .of_forall fun next => measurableSlope (hv.comp (continuous_const.prodMk continuous_id))
      (hs.comp (continuous_const.prodMk continuous_id)) (nonzero next)
  · filter_upwards [localBound] with next hnext
    filter_upwards [ae_restrict_mem measurable_chamber] with site member
    exact (normSlope_bound ..).trans (hnext site (chamber_subset_rectangle member)).le
  · exact integrable_const _
  · filter_upwards [ae_restrict_mem measurable_chamber] with site member
    exact (continuousAt_normSlope (nonzero arg site member)).comp (f := fun next => (value (next, site), speed (next, site)))
      (((hv.comp (continuous_id.prodMk continuous_const)).prodMk
        (hs.comp (continuous_id.prodMk continuous_const))).continuousAt)

theorem hasDerivAt_integral_norm {value speed : ℝ × Site → space} (hv : Continuous value) (hs : Continuous speed)
    (derivative : ∀ step site, HasDerivAt (fun amp => value (amp, site)) (speed (step, site)) step)
    (nonzero : ∀ site ∈ chamber, value (0, site) ≠ 0) :
    HasDerivAt (fun step => ∫ site, ‖value (step, site)‖ ∂μ)
      (∫ site, normSlope (value (0, site)) (speed (0, site)) ∂μ) 0 := by
  obtain ⟨bound, hbound⟩ := (isCompact_Icc.prod compact_rectangle).exists_bound_of_continuousOn
    (s := Icc (-1 : ℝ) 1 ×ˢ rectangle) hs.continuousOn
  refine (hasDerivAt_integral_of_dominated_loc_of_lip (F := fun step site => ‖value (step, site)‖)
    (bound := fun _ => bound) (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)) ?_ ?_ ?_ ?_ (integrable_const _) ?_).2
  · exact .of_forall fun step => (hv.comp (continuous_const.prodMk continuous_id)).norm.aestronglyMeasurable
  · exact ((hv.comp (continuous_const.prodMk continuous_id)).norm.continuousOn.integrableOn_compact compact_rectangle).mono_set chamber_subset_rectangle
  · exact measurableSlope (hv.comp (continuous_const.prodMk continuous_id)) (hs.comp (continuous_const.prodMk continuous_id)) nonzero
  · filter_upwards [ae_restrict_mem measurable_chamber] with site member
    have lip : LipschitzOnWith (Real.nnabs bound) (fun amp => value (amp, site)) (Icc (-1 : ℝ) 1) := by
      apply (convex_Icc ..).lipschitzOnWith_of_nnnorm_hasDerivWithin_le (fun amp _ => (derivative amp site).hasDerivWithinAt)
      intro amp hamp
      exact (show ‖speed (amp, site)‖ ≤ |bound| from (hbound _ ⟨hamp, chamber_subset_rectangle member⟩).trans (le_abs_self _))
    simpa only [Function.comp_def, one_mul] using lipschitzWith_one_norm.comp_lipschitzOnWith lip
  · filter_upwards [ae_restrict_mem measurable_chamber] with site member
    exact ((contDiffAt_norm ℝ (n := (1 : ℕ∞ω)) (nonzero site member)).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt 0 (derivative 0 site)

end Cartan.PhysicalChamberNormVariation
