import Cartan.Lib.PhysicalWeightedMeridianIntegral
import Cartan.Lib.PhysicalCenterEvenDoubling
import Cartan.Lib.PhysicalHessianOrbitCalibration
import Cartan.Lib.PhysicalAreaChamberJets
import Cartan.Lib.PhysicalSignedMassPairing
import Cartan.Proof.physical_short_displaced_meridian_regular
import Cartan.Proof.physical_short_positive_orbit_identification
import Cartan.Proof.physical_displaced_density_integrable_on_chamber

noncomputable section

open Set MeasureTheory Function
open scoped ContDiff

namespace Cartan.PhysicalCenterExactChamberMass

open PhysicalDistanceHomotopy PhysicalDistanceSchauder PhysicalChamberForms FoldedEndpointOrbits PhysicalSignedTube
open PhysicalSectionRealization PhysicalHessianOrbitCalibration MeridianAngularSampling MeridianAngularFiber

set_option maxHeartbeats 1000000 in
theorem even_chamber_calibration (dim : ℕ) (center : PhysicalCenter) (normal : Vec (dim + 6) → Vec (dim + 6))
    (small : dim = 4 ∨ dim = 6) (tube : SignedTube dim center normal) (bounds : ChamberBounds dim center) :
    EvenChamberCalibration dim center := by
  cases dim with
  | zero => omega
  | succ count =>
    let dim := count + 1
    have dimPos : 0 < dim := Nat.succ_pos _
    let : NeZero dim := ⟨dimPos.ne'⟩
    have zeroSigned : SignedC2 dim center 0 := ⟨contDiff_const, by intros; rfl, by intros; simp⟩
    have zeroShort : PhysicalSchauderVariation.inTube dim center 0 := fun _ _ => by norm_num
    have zeroMap : displacedSection dim center 0 = physicalPoint center := by
      funext beta label
      simp [displacedSection, sectionHeight, Round.normalPoint]
    have reg := Proof.physical_short_displaced_meridian_regular dim center normal small tube bounds 0 zeroSigned zeroShort
    have distinct := (Proof.physical_short_positive_orbit_identification dim center normal small tube 0 zeroSigned zeroShort).2
    have densityInt := Proof.physical_displaced_density_integrable_on_chamber dim center normal small tube bounds 0 contDiff_const
    rw [zeroMap] at reg distinct densityInt
    have factorPos := MeridianAngularMass.factor_pos dim dimPos
    refine ⟨calibration dim / (2 * MeridianAngularMass.factor dim),
      div_pos (PhysicalSignedMassPairing.calibration_pos dim) (mul_pos (by norm_num) factorPos), ?_⟩
    intro field regular rotated even
    let profile := uncurry (sectionHeight dim center field)
    let density := fun site : ℝ × ℝ => (geometry dim center site.1 site.2).density
    have sectionMem (site : ℝ × ℝ) (member : site ∈ chamber) := PhysicalAreaChamberJets.section_member tube ⟨site, member⟩
    have sectionCont : ContinuousOn (fun site : ℝ × ℝ => Polar.sectionPoint dim (physicalPoint center site.1 site.2)) chamber :=
      fun site member => ((Polar.contDiff_sectionPoint dim).continuous.continuousAt.comp
        (section_contDiffAt tube member).continuousAt).continuousWithinAt
    have profileReg : ContinuousOn profile chamber := regular.comp sectionCont sectionMem
    have posSubset : Round.inSpace (positiveSamples dim (physicalPoint center)) ⊆ centerSet dim center := by
      apply image_mono
      rintro point ⟨beta, label, inside, orbit⟩
      have box := PhysicalChamberOrbitSigns.mem_box (pair := (beta, label)) inside
      exact ⟨beta, box.1, label, box.2, orbit⟩
    have orbital (site : ℝ × ℝ) (hs : site ∈ chamber) (angle : Vec (dim + 5)) (ha : angle ∈ angles dim) :
        field (sweep dim (physicalPoint center) (site, angle)) = profile site := by
      obtain ⟨axis, unit, rotation, rfl⟩ := angle_rep ha
      let sample := physicalPoint center site.1 site.2
      have eqn := rotated rotation
      obtain ⟨orthogonal, effect⟩ := Polar.exists_axial_orthogonal (sectionAxis dim) axis ((sectionAxis_unit dim).trans unit.symm)
      have value := eqn orthogonal _ (sectionMem site hs)
      change field (act rotation orthogonal (Polar.sectionPoint dim sample)) = profile site at value
      rw [← meridian_eq_section, FoldedOrbitSymmetries.act_meridian, effect] at value
      change field (MeridianAngularSampling.sample sample (angleOf axis rotation)) = profile site
      rw [sample_angleOf]
      exact value
    have weighted := PhysicalWeightedMeridianIntegral.weighted_integral reg distinct densityInt (regular.mono posSubset) profileReg orbital
    have double := PhysicalCenterEvenDoubling.integral_double dimPos tube regular even
    change (∫ point in Round.inSpace (positiveSamples dim (physicalPoint center)), field point ∂Measure.hausdorffMeasure ((dim + 4 : ℕ) : ℝ)) =
      MeridianAngularMass.factor dim * ∫ site in chamber, density site * profile site at weighted
    have castSize : ((dim + 4 : ℕ) : ℝ) = (dim : ℝ) + 4 := by push_cast; rfl
    rw [castSize] at weighted
    have normalized : PhysicalCenterHausdorffEnergy.centerIntegral dim center field =
        2 * (MeridianAngularMass.factor dim * ∫ site in chamber, density site * profile site) := by
      exact double.trans (congrArg (2 * ·) weighted)
    obtain ⟨cap, bounded⟩ := (SchauderShortGraphMass.center_compact tube).exists_bound_of_continuousOn regular
    have productInt : IntegrableOn (fun site => density site * profile site) chamber :=
      densityInt.mul_bdd (profileReg.aestronglyMeasurable PhysicalAreaChamberMeasure.chamber_measurable)
        ((ae_restrict_mem PhysicalAreaChamberMeasure.chamber_measurable).mono fun site member => bounded _ (sectionMem site member))
    have chamberEq : chamberIntegral (fun beta label => density (beta, label) * profile (beta, label)) =
        ∫ site in chamber, density site * profile site := by
      refine (PhysicalAreaChamberMeasure.chamberIntegral_eq (fun beta label => density (beta, label) * profile (beta, label)) ((integrableOn_iff_comap_subtypeVal
        PhysicalAreaChamberMeasure.chamber_measurable).mp productInt)).trans ?_
      exact integral_subtype_comap PhysicalAreaChamberMeasure.chamber_measurable (fun site => density site * profile site)
    change calibration dim * chamberIntegral (fun beta label => density (beta, label) * profile (beta, label)) = _
    rw [chamberEq, normalized]
    field_simp [factorPos.ne']

end Cartan.PhysicalCenterExactChamberMass
