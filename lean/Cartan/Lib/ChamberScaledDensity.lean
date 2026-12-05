import Cartan.Lib.PhysicalAreaChamberMeasure

noncomputable section

open MeasureTheory Set

namespace Cartan.ChamberScaledDensity

open PhysicalAreaChamberMeasure PhysicalChamberForms

def scaledMeasure (factor : ℝ) (field : ℝ × ℝ → ℝ) : Measure Site :=
  baseMeasure.withDensity (fun site => ENNReal.ofReal (factor * field site.val))

theorem scaledMeasure_apply {factor : ℝ} {field : ℝ × ℝ → ℝ} (scale : 0 ≤ factor)
    (nonneg : ∀ site ∈ chamber, 0 ≤ field site) (finite : IntegrableOn field chamber)
    {sites : Set (ℝ × ℝ)} (meas : MeasurableSet sites) (inside : sites ⊆ chamber) :
    scaledMeasure factor field (Subtype.val ⁻¹' sites) = ENNReal.ofReal (factor * ∫ site in sites, field site) := by
  let embedding := MeasurableEmbedding.subtype_coe chamber_measurable
  have subtypeInt : (∫ site in (Subtype.val ⁻¹' sites : Set Site), field site.val ∂baseMeasure) =
      ∫ site in sites, field site := by
    rw [← embedding.setIntegral_map, baseMeasure, map_comap_subtype_coe chamber_measurable,
      Measure.restrict_restrict_of_subset inside]
  have integrable : Integrable (fun site : Site => field site.val) baseMeasure :=
    (integrableOn_iff_comap_subtypeVal chamber_measurable).mp finite
  rw [scaledMeasure, withDensity_apply _ (meas.preimage measurable_subtype_coe),
    ← ofReal_integral_eq_lintegral_ofReal ((integrable.const_mul factor).integrableOn)
      (ae_of_all _ fun site => mul_nonneg scale (nonneg site.val site.property)),
    integral_const_mul, subtypeInt]

theorem scaledMeasure_finite {factor : ℝ} {field : ℝ × ℝ → ℝ} (scale : 0 ≤ factor)
    (nonneg : ∀ site ∈ chamber, 0 ≤ field site) (finite : IntegrableOn field chamber) :
    IsFiniteMeasure (scaledMeasure factor field) := by
  constructor
  have whole : (Subtype.val ⁻¹' chamber : Set Site) = univ := by ext site; simp
  rw [← whole, scaledMeasure_apply scale nonneg finite chamber_measurable Subset.rfl]
  exact ENNReal.ofReal_lt_top

theorem integral_profile {factor : ℝ} {field : ℝ × ℝ → ℝ} (scale : 0 ≤ factor)
    (nonneg : ∀ site ∈ chamber, 0 ≤ field site) (finite : IntegrableOn field chamber)
    (profile : Field ℝ) (meas : Measurable (restrictField profile))
    (bound : ∃ upper : ℝ, ∀ site : Site, ‖restrictField profile site‖ ≤ upper) :
    (∫ site, restrictField profile site ∂scaledMeasure factor field) =
      factor * chamberIntegral (fun beta label => field (beta, label) * profile beta label) := by
  obtain ⟨upper, bounded⟩ := bound
  have integrable : Integrable (fun site : Site => field site.val) baseMeasure :=
    (integrableOn_iff_comap_subtypeVal chamber_measurable).mp finite
  have product := integrable.mul_bdd meas.aestronglyMeasurable (ae_of_all _ bounded)
  rw [chamberIntegral_eq (fun beta label => field (beta, label) * profile beta label) product, scaledMeasure,
    integral_withDensity_eq_integral_toReal_smul₀ (integrable.const_mul factor).aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro site
  change (ENNReal.ofReal (factor * field site.val)).toReal * restrictField profile site =
    factor * (field site.val * restrictField profile site)
  rw [ENNReal.toReal_ofReal (mul_nonneg scale (nonneg site.val site.property))]
  exact mul_assoc ..

end Cartan.ChamberScaledDensity
