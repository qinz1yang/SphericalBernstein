import Cartan.Spec.physical_center_even_integral_comparison
import Cartan.Lib.EmbeddedSphereHausdorffComparison
import Cartan.Lib.PhysicalEquatorEvenPullback
import Cartan.Lib.PhysicalSourceChamberIntegralBounds
import Cartan.Lib.EquatorMeridianRestriction
import Cartan.Lib.PhysicalAreaVariationData

noncomputable section

open Set MeasureTheory

namespace Cartan.Proof

open PhysicalCenterHausdorffEnergy PhysicalDistanceHomotopy PhysicalDistanceSchauder PhysicalDistanceMassForms
  PhysicalChamberForms PhysicalEquatorSampleIsometry PhysicalAreaChamberMeasure

theorem physical_center_even_integral_comparison : Cartan.Spec.physical_center_even_integral_comparison := by
  intro weyl dim center normal small tube bounds
  have dimension : 2 ≤ dim := by omega
  let : NeZero dim := ⟨by omega⟩
  obtain ⟨factor, factorPos, formula⟩ := weyl dim dimension
  obtain ⟨parametrize, embedding, image, samples, _⟩ := tube.parametrization
  have target : range (fun foot => (parametrize foot).val) = centerSet dim center := by
    change range (Subtype.val ∘ parametrize) = Subtype.val '' PhysicalSignedTube.surface dim center
    rw [range_comp, image]
  obtain ⟨forward, backward, forwardPos, backwardPos, compare⟩ := EmbeddedSphereHausdorffComparison.integral_comparison
    embedding (by positivity) (source_finite dim)
  obtain ⟨lower, upper, lowerPos, upperPos, chamberBounds⟩ :=
    PhysicalSourceChamberIntegralBounds.integral_comparison dimension bounds
  refine ⟨lower / (forward * factor), (upper / factor) * backward, by positivity, by positivity, ?_⟩
  intro field regular nonneg rotated even
  obtain ⟨lifted, liftCont, liftRot, liftEven, footEq, sectionEq⟩ := PhysicalEquatorEvenPullback.exists_pullback
    tube embedding.contMDiff.continuous image samples field regular rotated even
  let profile := EquatorChamber.profile dim lifted
  let source := chamberIntegral (fun beta label => sourceDensity dim beta label * profile beta label)
  have profileCont : Continuous (fun pair : ℝ × ℝ => profile pair.1 pair.2) :=
    continuousOn_univ.mp (liftCont.comp (EquatorMeridianRestriction.meridian_smooth dim).continuous.continuousOn
      (fun pair _ => EquatorMeridianRestriction.meridian_mem (by omega : 1 ≤ dim) pair.1 pair.2))
  have measurable : Measurable (restrictField profile) := (profileCont.comp continuous_subtype_val).measurable
  obtain ⟨cap, bound⟩ := (Polar.Latitude.compact_base dim).exists_bound_of_continuousOn liftCont
  have bounded : ∃ bound, ∀ site, ‖restrictField profile site‖ ≤ bound :=
    ⟨cap, fun site => bound _ (EquatorMeridianRestriction.meridian_mem (by omega : 1 ≤ dim) site.1.1 site.1.2)⟩
  have profileNonneg (site : Site) : 0 ≤ restrictField profile site := by
    change 0 ≤ EquatorChamber.profile dim lifted site.1.1 site.1.2
    rw [sectionEq _ _ site.2]
    exact nonneg _ (PhysicalHeightSection.section_mem tube ⟨site.2.1.1.le, site.2.1.2.le⟩
      ⟨by linarith [site.2.2.1, Real.pi_pos], site.2.2.2.le⟩)
  have chamberEq : weightedIntegral dim center (sectionHeight dim center field) = weightedIntegral dim center profile := by
    apply congrArg (calibration dim * ·)
    apply PhysicalAreaVariationData.chamberIntegral_congr
    intro beta label inside
    exact congrArg ((geometry dim center beta label).density * ·) (sectionEq beta label inside).symm
  have weightEq : chamberIntegral (EquatorChamber.weightedProfile dim lifted) = source := by
    apply PhysicalAreaVariationData.chamberIntegral_congr
    intro beta label _
    unfold EquatorChamber.weightedProfile EquatorChamber.angularWeight sourceDensity
    dsimp only [profile]
    ring
  have massEq : (∫ foot, field (parametrize foot).val ∂μH[(dim : ℝ) + 4]) = factor * source := by
    rw [← weightEq, ← formula lifted liftCont liftRot liftEven, area_eq]
    exact integral_congr_ae (ae_of_all _ (fun foot => (footEq foot).symm))
  have positiveFoot (foot : Sphere (dim + 4)) := nonneg (parametrize foot).val (target ▸ mem_range_self foot)
  have estimate := compare field (target ▸ regular) positiveFoot
  change (∫ point in range (fun foot => (parametrize foot).val), field point ∂μH[(dim : ℝ) + 4]) ≤
    forward * (∫ foot, field (parametrize foot).val ∂μH[(dim : ℝ) + 4]) ∧ _ at estimate
  rw [target, massEq] at estimate
  have chamberEst := chamberBounds profile measurable bounded profileNonneg
  change lower * source ≤ weightedIntegral dim center profile ∧ weightedIntegral dim center profile ≤ upper * source at chamberEst
  dsimp only
  rw [chamberEq]
  constructor
  · calc
      _ ≤ lower / (forward * factor) * (forward * (factor * source)) :=
        mul_le_mul_of_nonneg_left estimate.1 (by positivity)
      _ = lower * source := by field_simp
      _ ≤ _ := chamberEst.1
  · calc
      _ ≤ upper * source := chamberEst.2
      _ = (upper / factor) * (factor * source) := by field_simp
      _ ≤ (upper / factor) * (backward * centerIntegral dim center field) :=
        mul_le_mul_of_nonneg_left estimate.2 (by positivity)
      _ = _ := (mul_assoc ..).symm

end Cartan.Proof
