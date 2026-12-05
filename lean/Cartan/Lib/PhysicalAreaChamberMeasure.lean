import Cartan.Lib.PhysicalDistanceMassForms
import Cartan.Lib.PhysicalChamberOrbitSigns

noncomputable section

open Set MeasureTheory Filter Topology

namespace Cartan.PhysicalAreaChamberMeasure

open PhysicalChamberForms PhysicalDistanceMassForms PhysicalChamberOrbitSigns

abbrev Site := ↥chamber

def baseMeasure : Measure Site := Measure.comap Subtype.val volume

theorem chamber_measurable : MeasurableSet chamber := measurableSet_Ioo.prod measurableSet_Ioo

instance : IsFiniteMeasure baseMeasure := by
  constructor
  rw [baseMeasure, comap_subtype_coe_apply chamber_measurable, image_univ, Subtype.range_coe,
    chamber, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

def restrictField {target : Type*} (field : Field target) (site : Site) := field site.1.1 site.1.2

theorem chamberIntegral_eq (field : Field ℝ) (finite : Integrable (restrictField field) baseMeasure) :
    chamberIntegral field = ∫ site, restrictField field site ∂baseMeasure := by
  let whole := Function.uncurry field
  have integrable : IntegrableOn whole chamber volume := (integrableOn_iff_comap_subtypeVal chamber_measurable).2 finite
  rw [show (∫ site, restrictField field site ∂baseMeasure) = ∫ pair in chamber, whole pair from
    integral_subtype_comap chamber_measurable whole, chamber, Measure.volume_eq_prod,
    setIntegral_prod whole integrable]
  unfold chamberIntegral
  simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2),
    intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 6), integral_Ioc_eq_integral_Ioo]
  rfl

variable {dim : ℕ} {center : PhysicalCenter}

def density (dim : ℕ) (center : PhysicalCenter) (site : Site) := (geometry dim center site.1.1 site.1.2).density

theorem density_continuous (bounds : ChamberBounds dim center) : Continuous (density dim center) :=
  continuousOn_iff_continuous_domRestrict.mp bounds.regular.1

theorem density_bounds (bounds : ChamberBounds dim center) :
    ∃ bound : ℝ, ∀ site : Site, 0 ≤ density dim center site ∧ density dim center site ≤ bound := by
  obtain ⟨lower, upper, lo, hi, compare⟩ := bounds.comparison
  refine ⟨upper, fun site => ?_⟩
  have comp := compare site.1.1 site.1.2 site.2
  have sinPos := sin_beta_pos site.2.1
  have cosPos := cos_beta_pos site.2.1
  have labelPos : 0 ≤ Real.cos (3 * site.1.2) := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [site.2.2.1, Real.pi_pos], by linarith [site.2.2.2]⟩
  have src : 0 ≤ sourceDensity dim site.1.1 site.1.2 := by unfold sourceDensity; positivity
  have srcLe : sourceDensity dim site.1.1 site.1.2 ≤ 1 := by
    unfold sourceDensity
    exact mul_le_one₀ (mul_le_one₀ (pow_le_one₀ sinPos.le (Real.sin_le_one _))
      (pow_nonneg cosPos.le _) (pow_le_one₀ cosPos.le (Real.cos_le_one _))) labelPos (Real.cos_le_one _)
  exact ⟨(mul_nonneg lo.le src).trans comp.1, comp.2.1.trans (mul_le_of_le_one_right hi.le srcLe)⟩

theorem calibration_nonneg (dim : ℕ) : 0 ≤ calibration dim := by
  unfold calibration
  split <;> positivity

def weight (dim : ℕ) (center : PhysicalCenter) (site : Site) := calibration dim * density dim center site

def measure (dim : ℕ) (center : PhysicalCenter) : Measure Site :=
  baseMeasure.withDensity fun site => ENNReal.ofReal (weight dim center site)

theorem finite_measure (bounds : ChamberBounds dim center) : IsFiniteMeasure (measure dim center) := by
  obtain ⟨upper, hupper⟩ := density_bounds bounds
  apply isFiniteMeasure_withDensity
  apply ne_top_of_le_ne_top (b := ∫⁻ _ : Site, ENNReal.ofReal (calibration dim * upper) ∂baseMeasure)
  · simp [ENNReal.mul_ne_top, measure_ne_top]
  · apply lintegral_mono
    intro site
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hupper site).2 (calibration_nonneg _))

theorem bounded_integrable {space : Type*} [MeasurableSpace space] {meas : Measure space}
    [IsFiniteMeasure meas] {field : space → ℝ} (hm : Measurable field)
    (hb : ∃ bound, ∀ site, ‖field site‖ ≤ bound) : Integrable field meas := by
  obtain ⟨bound, hbound⟩ := hb
  exact (memLp_top_of_bound hm.aestronglyMeasurable bound (ae_of_all _ hbound)).integrable (by norm_num)

theorem weightedIntegral_eq (bounds : ChamberBounds dim center) (field : Field ℝ)
    (hm : Measurable (restrictField field)) (hb : ∃ bound, ∀ site, ‖restrictField field site‖ ≤ bound) :
    weightedIntegral dim center field = ∫ site, restrictField field site ∂measure dim center := by
  obtain ⟨upper, hupper⟩ := density_bounds bounds
  obtain ⟨bound, hbound⟩ := hb
  have finite : Integrable (fun site => density dim center site * restrictField field site) baseMeasure := by
    apply bounded_integrable ((density_continuous bounds).measurable.mul hm)
    refine ⟨upper * bound, fun site => ?_⟩
    change ‖density dim center site * restrictField field site‖ ≤ _
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hupper site).1]
    exact mul_le_mul (hupper site).2 (hbound site) (norm_nonneg _) ((hupper site).1.trans (hupper site).2)
  have hw : Measurable (weight dim center) := measurable_const.mul (density_continuous bounds).measurable
  rw [weightedIntegral, chamberIntegral_eq (fun beta label => (geometry dim center beta label).density * field beta label) finite, measure,
    integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)),
    ← integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro site
  change _ = (ENNReal.ofReal (calibration dim * density dim center site)).toReal * restrictField field site
  rw [ENNReal.toReal_ofReal (mul_nonneg (calibration_nonneg dim) (hupper site).1)]
  change _ = (calibration dim * _) * _
  exact (mul_assoc ..).symm

end Cartan.PhysicalAreaChamberMeasure
