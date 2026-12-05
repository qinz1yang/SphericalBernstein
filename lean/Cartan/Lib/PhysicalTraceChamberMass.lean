import Cartan.Lib.PhysicalAreaEnergyIntegrals
import Cartan.Lib.PhysicalHeightSection
import Cartan.Lib.PhysicalHessianEnergyCore

noncomputable section

open Set MeasureTheory

namespace Cartan.PhysicalTraceChamberMass

open PhysicalAreaChamberMeasure PhysicalAreaEnergyIntegrals PhysicalChamberForms
open PhysicalDistanceHomotopy PhysicalDistanceSchauder PhysicalHessianEnergyCore

def sample (dim : ℕ) (center : PhysicalCenter) : Height dim →ₗ[ℝ] (Site → ℝ) where
  toFun field site := sectionHeight dim center field site.val.1 site.val.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {dim : ℕ} {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)}

theorem sample_bounded [NeZero dim] (tube : PhysicalSignedTube.SignedTube dim center normal)
    {field : Height dim} (regular : Continuous field) : BoundedMeasurable (sample dim center field) := by
  obtain ⟨extension, smooth, agrees⟩ := PhysicalSectionRealization.section_extension tube
  let model := field ∘ Polar.sectionPoint dim ∘ extension
  have cont : Continuous model := regular.comp ((Polar.contDiff_sectionPoint dim).continuous.comp smooth.continuous)
  have equal : (fun site : Site => model site.val) = sample dim center field := by
    funext site
    change field (Polar.sectionPoint dim (extension (site.val.1, site.val.2))) = _
    rw [agrees _ ⟨site.property.1.1.le, site.property.1.2.le⟩ _
      ⟨by linarith [site.property.2.1, Real.pi_pos], site.property.2.2.le⟩]
    rfl
  rw [← equal]
  have compact : IsCompact (Icc (0 : ℝ) (Real.pi / 2) ×ˢ Icc (0 : ℝ) (Real.pi / 6)) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨cap, bound⟩ := compact.exists_bound_of_continuousOn cont.continuousOn
  exact ⟨(cont.comp continuous_subtype_val).measurable, cap, fun site =>
    bound site.val ⟨⟨site.property.1.1.le, site.property.1.2.le⟩, ⟨site.property.2.1.le, site.property.2.2.le⟩⟩⟩

theorem mass_integral (bounds : ChamberBounds dim center) (left right : Height dim)
    (first : BoundedMeasurable (sample dim center left)) (second : BoundedMeasurable (sample dim center right)) :
    massPair dim center left right = ∫ site, sample dim center left site * sample dim center right site ∂measure dim center := by
  unfold massPair
  simp_rw [mul_assoc]
  exact weightedIntegral_eq bounds (fun beta label =>
    sectionHeight dim center left beta label * sectionHeight dim center right beta label)
    (first.mul second).meas (first.mul second).bound

theorem mass_congr_left [NeZero dim] (tube : PhysicalSignedTube.SignedTube dim center normal)
    {left right : Height dim} (agrees : EqOn left right (centerSet dim center)) (test : Height dim) :
    massPair dim center left test = massPair dim center right test := by
  unfold massPair
  apply congrArg (calibration dim * ·)
  apply PhysicalAreaVariationData.chamberIntegral_congr
  intro beta label inside
  have equal := agrees (PhysicalHeightSection.section_mem tube ⟨inside.1.1.le, inside.1.2.le⟩
    ⟨by linarith [inside.2.1, Real.pi_pos], inside.2.2.le⟩)
  simp only [sectionHeight, equal]

theorem gradientEnergy_nonneg (bounds : ChamberBounds dim center) (test : Test dim center) :
    0 ≤ PhysicalDistanceMassForms.gradientEnergy test := by
  obtain ⟨lower, _, positive, _, compare⟩ := bounds.comparison
  obtain ⟨_, densityBound⟩ := PhysicalAreaChamberMeasure.density_bounds bounds
  unfold PhysicalDistanceMassForms.gradientEnergy PhysicalDistanceMassForms.weightedIntegral chamberIntegral
  apply mul_nonneg (calibration_nonneg dim)
  rw [intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo]
  apply setIntegral_nonneg measurableSet_Ioo
  intro beta radial
  rw [intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo]
  apply setIntegral_nonneg measurableSet_Ioo
  intro label angular
  apply mul_nonneg (densityBound ⟨(beta, label), radial, angular⟩).1
  exact (mul_nonneg positive.le (add_nonneg (sq_nonneg _) (sq_nonneg _))).trans
    ((compare beta label ⟨radial, angular⟩).2.2 (PhysicalDistanceMassForms.sectionJet dim center test.val beta label)).1

end Cartan.PhysicalTraceChamberMass
