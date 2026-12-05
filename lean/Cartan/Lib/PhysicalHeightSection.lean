import Cartan.Lib.PhysicalDistanceHomotopy
import Cartan.Lib.PhysicalSectionRealization
import Cartan.Lib.FoldedReflectionBinding

noncomputable section

open Set Metric
open scoped ContDiff

namespace Cartan.PhysicalHeightSection

open PhysicalSectionRealization PhysicalDistanceHomotopy FoldedLabelReflection

theorem angle_neg_label (center : PhysicalCenter) (beta label : ℝ) :
    physicalAngle center beta (-label) = -physicalAngle center beta label := by
  unfold physicalAngle
  simp only [mul_neg, Real.sin_neg, neg_sq, seed_neg, neg_mul, neg_add_rev, add_comm]

theorem point_neg_label (center : PhysicalCenter) (beta label : ℝ) :
    physicalPoint center beta (-label) = mirror (physicalPoint center beta label) := by
  simp only [physicalPoint, physicalFrame, frame_neg, angle_neg_label, Real.cos_neg, Real.sin_neg,
    neg_smul, smul_neg, neg_neg, mirror_add, mirror_smul]

variable {dim : ℕ} [NeZero dim] {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)}
  (tube : PhysicalSignedTube.SignedTube dim center normal)

include tube

theorem section_mem {beta label : ℝ} (hb : beta ∈ Icc 0 (Real.pi / 2))
    (hl : label ∈ Icc (-(Real.pi / 6)) (Real.pi / 6)) :
    Polar.sectionPoint dim (physicalPoint center beta label) ∈
      Round.inSpace (PhysicalSignedTube.surface dim center) := by
  obtain ⟨parametrize, _, image, realizes, _⟩ := tube.parametrization
  let foot := sourceFoot dim (beta, label)
  refine ⟨parametrize foot, image ▸ mem_range_self foot, ?_⟩
  simpa only [action_identity, meridian_eq_section] using
    realizes beta hb label hl 1 (sectionAxis dim) (sectionAxis_unit dim) foot rfl

theorem height_extension {height : Height dim} (signed : SignedC2 dim center height) :
    ∃ extension : ℝ × ℝ → ℝ, ContDiff ℝ 2 extension ∧
      ∀ beta ∈ Icc (0 : ℝ) (Real.pi / 2), ∀ label ∈ Icc (-(Real.pi / 6)) (Real.pi / 6),
        extension (beta, label) = sectionHeight dim center height beta label := by
  obtain ⟨extension, smooth, agrees⟩ := section_extension tube
  refine ⟨height ∘ Polar.sectionPoint dim ∘ extension,
    signed.regular.comp (((Polar.contDiff_sectionPoint dim).of_le (by decide)).comp
      (smooth.of_le (by decide))), ?_⟩
  intro beta hb label hl
  simp [sectionHeight, agrees beta hb label hl]

theorem height_neg_label {height : Height dim} (signed : SignedC2 dim center height)
    {beta label : ℝ} (hb : beta ∈ Icc 0 (Real.pi / 2))
    (hl : label ∈ Icc (-(Real.pi / 6)) (Real.pi / 6)) :
    sectionHeight dim center height beta (-label) = -sectionHeight dim center height beta label := by
  have hneg : -label ∈ Icc (-(Real.pi / 6)) (Real.pi / 6) := ⟨by linarith [hl.2], by linarith [hl.1]⟩
  obtain ⟨rotation, action⟩ := FoldedReflectionBinding.reflected_meridian (sectionAxis dim)
    (physicalPoint center beta label)
  rw [← point_neg_label, meridian_eq_section, meridian_eq_section] at action
  exact (signed.rotated rotation 1 _ (section_mem tube hb hneg)).symm.trans
    (action ▸ signed.reflected _ (section_mem tube hb hl))

theorem height_eq_zero_of_interior {height : Height dim} (signed : SignedC2 dim center height)
    (zero : ∀ beta label, interior beta label → sectionHeight dim center height beta label = 0) :
    ∀ point ∈ Round.inSpace (PhysicalSignedTube.surface dim center), height point = 0 := by
  obtain ⟨extension, smooth, agrees⟩ := height_extension tube signed
  have onOpen : EqOn extension (fun _ => 0) PhysicalChamberForms.chamber := by
    rintro ⟨beta, label⟩ ⟨hb, hl⟩
    exact (agrees beta ⟨hb.1.le, hb.2.le⟩ label ⟨by linarith [Real.pi_pos, hl.1], hl.2.le⟩).trans
      (zero beta label ⟨hb, hl⟩)
  have onClosed := onOpen.closure smooth.continuous continuous_const
  rw [PhysicalChamberForms.chamber, closure_prod_eq, closure_Ioo (by positivity : (0 : ℝ) ≠ Real.pi / 2),
    closure_Ioo (by positivity : (0 : ℝ) ≠ Real.pi / 6)] at onClosed
  have onPositive (beta label : ℝ) (hb : beta ∈ Icc 0 (Real.pi / 2))
      (hl : label ∈ Icc 0 (Real.pi / 6)) : sectionHeight dim center height beta label = 0 :=
    (agrees beta hb label ⟨by linarith [Real.pi_pos, hl.1], hl.2⟩).symm.trans (onClosed ⟨hb, hl⟩)
  rintro _ ⟨point, ⟨beta, hb, label, hl, axis, unit, rotation, value⟩, rfl⟩
  have onLabel : sectionHeight dim center height beta label = 0 := by
    by_cases pos : 0 ≤ label
    · exact onPositive beta label hb ⟨pos, hl.2⟩
    · have negZero := onPositive beta (-label) hb ⟨by linarith, by linarith [hl.1]⟩
      rw [height_neg_label tube signed hb hl] at negZero
      exact neg_eq_zero.mp negZero
  obtain ⟨orthogonal, move⟩ := Polar.exists_axial_orthogonal (sectionAxis dim) axis
    ((sectionAxis_unit dim).trans unit.symm)
  have orbit := FoldedOrbitSymmetries.act_meridian rotation orthogonal (sectionAxis dim)
    (physicalPoint center beta label)
  rw [move, meridian_eq_section] at orbit
  rw [value, ← orbit, signed.rotated rotation orthogonal _ (section_mem tube hb hl)]
  exact onLabel

end Cartan.PhysicalHeightSection
