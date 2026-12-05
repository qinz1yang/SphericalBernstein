import Cartan.Lib.PhysicalAreaChamberMeasure
import Cartan.Lib.PhysicalSignedMassPairing

noncomputable section

open Set MeasureTheory

namespace Cartan.PhysicalSourceChamberIntegralBounds

open PhysicalAreaChamberMeasure PhysicalChamberForms PhysicalDistanceMassForms

theorem integral_comparison {dim : ℕ} {center : PhysicalCenter} (dimension : 2 ≤ dim)
    (bounds : ChamberBounds dim center) : ∃ lower upper : ℝ, 0 < lower ∧ 0 < upper ∧
    ∀ field : Field ℝ, Measurable (restrictField field) → (∃ bound, ∀ site, ‖restrictField field site‖ ≤ bound) →
      (∀ site, 0 ≤ restrictField field site) →
      let source := chamberIntegral (fun beta label => sourceDensity dim beta label * field beta label)
      lower * source ≤ weightedIntegral dim center field ∧ weightedIntegral dim center field ≤ upper * source := by
  obtain ⟨lower, upper, lowerPos, upperPos, compare⟩ := bounds.comparison
  have calibrated := PhysicalSignedMassPairing.calibration_pos dim
  refine ⟨calibration dim * lower, calibration dim * upper, mul_pos calibrated lowerPos,
    mul_pos calibrated upperPos, ?_⟩
  intro field measurable bounded nonneg
  dsimp only
  obtain ⟨cap, capped⟩ := bounded
  let source := restrictField (sourceDensity dim)
  have sourceCont : Continuous source := by
    change Continuous (fun site : Site => Real.sin site.1.1 ^ 4 * Real.cos site.1.1 ^ (dim - 1) * Real.cos (3 * site.1.2))
    fun_prop
  have sourceBound (site : Site) : 0 ≤ source site ∧ source site ≤ 1 := by
    obtain ⟨radial, radialLe, _⟩ := PhysicalTrialEnergyComparison.radialWeight_bounds dimension site.2.1
    obtain ⟨angular, angularLe, _⟩ := PhysicalTrialEnergyComparison.angle_bounds site.2.2
    exact ⟨mul_nonneg radial angular, (mul_le_of_le_one_right radial angularLe).trans radialLe⟩
  let trace := restrictField field
  let src := fun site => source site * trace site
  let phys := fun site => density dim center site * trace site
  have srcInt : Integrable src baseMeasure := by
    apply bounded_integrable (sourceCont.measurable.mul measurable)
    refine ⟨cap, fun site => ?_⟩
    change ‖source site * trace site‖ ≤ cap
    rw [norm_mul, Real.norm_eq_abs (source site), abs_of_nonneg (sourceBound site).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (sourceBound site).2).trans (capped site)
  have physInt : Integrable phys baseMeasure := by
    obtain ⟨rho, hrho⟩ := density_bounds bounds
    apply bounded_integrable ((density_continuous bounds).measurable.mul measurable)
    refine ⟨rho * cap, fun site => ?_⟩
    change ‖density dim center site * trace site‖ ≤ rho * cap
    rw [norm_mul, Real.norm_eq_abs (density dim center site), abs_of_nonneg (hrho site).1]
    exact mul_le_mul (hrho site).2 (capped site) (norm_nonneg _) ((hrho site).1.trans (hrho site).2)
  have lo : lower * (∫ site, src site ∂baseMeasure) ≤ ∫ site, phys site ∂baseMeasure := by
    rw [← integral_const_mul]
    apply integral_mono (srcInt.const_mul lower) physInt
    intro site
    change lower * (source site * trace site) ≤ _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (compare _ _ site.2).1 (nonneg site)
  have hi : (∫ site, phys site ∂baseMeasure) ≤ upper * ∫ site, src site ∂baseMeasure := by
    rw [← integral_const_mul]
    apply integral_mono physInt (srcInt.const_mul upper)
    intro site
    change _ ≤ upper * (source site * trace site)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (compare _ _ site.2).2.1 (nonneg site)
  rw [weightedIntegral, chamberIntegral_eq (fun beta label => sourceDensity dim beta label * field beta label) srcInt,
    chamberIntegral_eq (fun beta label => (geometry dim center beta label).density * field beta label) physInt,
    mul_assoc, mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_left lo calibrated.le, mul_le_mul_of_nonneg_left hi calibrated.le⟩

end Cartan.PhysicalSourceChamberIntegralBounds
