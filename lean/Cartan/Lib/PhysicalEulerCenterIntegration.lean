import Cartan.Lib.MeridianEulerWeightedArea
import Cartan.Lib.PhysicalEulerOrbitCalibration
import Cartan.Lib.PhysicalContinuousTraceChamber

noncomputable section

open Set MeasureTheory

namespace Cartan.PhysicalEulerCenterIntegration

open PhysicalDistanceHomotopy PhysicalDistanceSchauder PhysicalSignedTube PhysicalChamberForms
open MeridianAngularFiber MeridianAngularSampling PhysicalSectionRealization PhysicalEulerOrbitCalibration

theorem invariant_center_integral {dim : ℕ} {center : PhysicalCenter} {normal : Vec (dim+6) → Vec (dim+6)}
    (dimension : dim = 4 ∨ dim = 6) (tube : SignedTube dim center normal) (bounds : ChamberBounds dim center)
    {weight : Height dim} (continuous : Continuous weight)
    (rotated : ∀ rotation orthogonal point, point ∈ centerSet dim center → weight (act rotation orthogonal point) = weight point)
    (even : ∀ point ∈ centerSet dim center, weight (reflection dim point) = weight point) :
    (∫ point, weight point ∂EulerAtlasCarrierPairing.mass dim center) =
      (2 * MeridianAngularMass.factor dim) * chamberIntegral (fun beta label =>
        (geometry dim center beta label).density * sectionHeight dim center weight beta label) := by
  let _ : NeZero dim := ⟨by omega⟩
  have zeroSigned : SignedC2 dim center 0 := ⟨contDiff_const, fun _ _ _ _ => rfl, fun _ _ => neg_zero.symm⟩
  have zeroShort : PhysicalSchauderVariation.inTube dim center 0 := fun _ _ => by norm_num
  have zeroSection : displacedSection dim center 0 = physicalPoint center := by
    funext beta label
    simp [displacedSection, sectionHeight, Round.normalPoint]
  have regular := Proof.physical_short_displaced_meridian_regular dim center normal dimension tube bounds 0 zeroSigned zeroShort
  have separate := (Proof.physical_short_positive_orbit_identification dim center normal dimension tube 0 zeroSigned zeroShort).2
  have densityInt := Proof.physical_displaced_density_integrable_on_chamber dim center normal dimension tube bounds 0 contDiff_const
  rw [zeroSection] at regular separate densityInt
  let profile := Function.uncurry (sectionHeight dim center weight)
  have profileCont := PhysicalContinuousTraceChamber.section_continuousOn_closed tube continuous.continuousOn
  have onChamber : ContinuousOn profile chamber := profileCont.mono PhysicalSignedMassPairing.chamber_subset_closed
  obtain ⟨cap, bounded⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn profileCont
  have weightedInt := PhysicalSignedMassPairing.integrable_weighted_of_bounded (by omega : 2 ≤ dim) bounds onChamber
    (fun site inside => bounded site (PhysicalSignedMassPairing.chamber_subset_closed inside))
  have asChamber := PhysicalTrialQuadrature.integral_eq weightedInt
  rw [PhysicalTrialQuadrature.integral, PhysicalTrialQuadrature.rectangle_eq] at asChamber
  rw [PhysicalTrialQuadrature.rectangle_eq] at weightedInt
  have samples (site : ℝ × ℝ) (inside : site ∈ chamber) (angle) (member : angle ∈ angles dim) :
      weight (sweep dim (physicalPoint center) (site, angle)) = profile site := by
    let point := physicalPoint center site.1 site.2
    have inOrbit := mem_image_of_mem (sample point) member
    rw [orbit_image (regular site.1 site.2 inside).2.1] at inOrbit
    obtain ⟨spherePoint, ⟨axis, unit, rotation, placed⟩, same⟩ := inOrbit
    obtain ⟨orthogonal, move⟩ := Polar.exists_axial_orthogonal (sectionAxis dim) axis ((sectionAxis_unit dim).trans unit.symm)
    have orbit := FoldedOrbitSymmetries.act_meridian rotation orthogonal (sectionAxis dim) point
    rw [move, meridian_eq_section] at orbit
    change weight (sample point angle) = weight (Polar.sectionPoint dim point)
    rw [← same, placed, ← orbit]
    exact rotated _ _ _ (PhysicalHeightSection.section_mem tube ⟨inside.1.1.le, inside.1.2.le⟩
      ⟨by linarith [inside.2.1, Real.pi_pos], inside.2.2.le⟩)
  have weightInt : IntegrableOn weight (front dim center) (μH[((dim+4 : ℕ) : ℝ)]) :=
    (show IntegrableOn weight (centerSet dim center) _ from EulerAtlasCarrierPairing.integrable_center tube continuous).mono_set front_subset
  have halfArea := MeridianEulerWeightedArea.positive_integral (by omega : 0 < dim) regular separate densityInt continuous
    (onChamber.aemeasurable PhysicalTrialQuadrature.chamber_measurable) samples weightInt weightedInt
  change (∫ point in front dim center, weight point ∂μH[((dim+4 : ℕ) : ℝ)]) = _ at halfArea
  rw [reflected_integral dimension tube continuous even, halfArea, asChamber, mul_assoc]
  rfl

end Cartan.PhysicalEulerCenterIntegration
