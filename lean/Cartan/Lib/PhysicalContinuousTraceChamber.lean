import Cartan.Lib.PhysicalDistanceSchauder
import Cartan.Lib.PhysicalHeightSection
import Cartan.Lib.PhysicalSignedMassPairing

noncomputable section

open Set

namespace Cartan.PhysicalContinuousTraceChamber

open PhysicalDistanceHomotopy PhysicalDistanceSchauder PhysicalSectionRealization
open PhysicalSignedMassPairing PhysicalTrialQuadrature

variable {dim : ℕ} [NeZero dim] {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)}
  {field : Height dim}

theorem section_continuousOn_closed (tube : PhysicalSignedTube.SignedTube dim center normal)
    (regular : ContinuousOn field (centerSet dim center)) :
    ContinuousOn (Function.uncurry (sectionHeight dim center field)) closedChamber := by
  obtain ⟨extension, smooth, agrees⟩ := section_extension tube
  have labels {label : ℝ} (member : label ∈ Icc 0 angleEnd) : label ∈ Icc (-angleEnd) angleEnd :=
    ⟨(neg_nonpos.mpr (by positivity : 0 ≤ Real.pi / 6)).trans member.1, member.2⟩
  have sectionRegular : ContinuousOn (Function.uncurry (physicalPoint center)) closedChamber :=
    smooth.continuous.continuousOn.congr fun point hp =>
      (agrees point.1 hp.1 point.2 (labels hp.2)).symm
  exact regular.comp ((Polar.contDiff_sectionPoint dim).continuous.comp_continuousOn sectionRegular)
    fun point hp => PhysicalHeightSection.section_mem tube hp.1 (labels hp.2)

theorem eqOn_zero_of_closed_chamber (tube : PhysicalSignedTube.SignedTube dim center normal)
    (signed : SignedTrace dim center field)
    (zero : EqOn (Function.uncurry (sectionHeight dim center field)) 0 closedChamber) :
    EqOn field 0 (centerSet dim center) := by
  rintro _ ⟨point, ⟨beta, hb, label, hl, axis, unit, rotation, value⟩, rfl⟩
  have sectionZero : sectionHeight dim center field beta label = 0 := by
    by_cases positive : 0 ≤ label
    · exact zero (x := (beta, label)) ⟨hb, positive, hl.2⟩
    · have opposite : -label ∈ Icc 0 angleEnd :=
        ⟨by linarith, by simpa only [neg_neg] using neg_le_neg hl.1⟩
      have mirrored : -label ∈ Icc (-angleEnd) angleEnd := ⟨neg_le_neg hl.2, opposite.2⟩
      obtain ⟨reorder, action⟩ := FoldedReflectionBinding.reflected_meridian (sectionAxis dim)
        (physicalPoint center beta label)
      rw [← PhysicalHeightSection.point_neg_label, meridian_eq_section, meridian_eq_section] at action
      have odd := signed.2 _ (PhysicalHeightSection.section_mem tube hb hl)
      rw [action, signed.1 reorder 1 _ (PhysicalHeightSection.section_mem tube hb mirrored)] at odd
      exact neg_eq_zero.mp (odd.symm.trans (zero (x := (beta, -label)) ⟨hb, opposite⟩))
  obtain ⟨orthogonal, move⟩ := Polar.exists_axial_orthogonal (sectionAxis dim) axis
    ((sectionAxis_unit dim).trans unit.symm)
  have orbit := FoldedOrbitSymmetries.act_meridian rotation orthogonal (sectionAxis dim)
    (physicalPoint center beta label)
  rw [move, meridian_eq_section] at orbit
  change field point.val = 0
  rw [value, ← orbit, signed.1 rotation orthogonal _ (PhysicalHeightSection.section_mem tube hb hl)]
  exact sectionZero

end Cartan.PhysicalContinuousTraceChamber
