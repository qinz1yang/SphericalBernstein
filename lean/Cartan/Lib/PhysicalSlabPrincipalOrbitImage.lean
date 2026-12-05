import Cartan.Lib.PhysicalGraphChamberProfile
import Cartan.Lib.PhysicalHeightSection
import Cartan.Lib.PhysicalSourceChamberHalves
import Cartan.Lib.SignedTubeGraphImageMass

noncomputable section

open Set

namespace Cartan.PhysicalSlabPrincipalOrbitImage

open PhysicalSignedTube PhysicalDistanceHomotopy PhysicalSectionRealization PhysicalGraphChamberProfile
open PhysicalSourceChamberHalves SignedTubeGraphImageMass

variable {dim : ℕ} [NeZero dim] {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)}
  {height : Height dim}

private theorem meridian_iff_moved {sample : Vec 4} {point : Sphere (dim + 5)} :
    point ∈ Folded.meridianOrbit dim sample ↔ ∃ rotation orthogonal,
      point.val = act rotation orthogonal (Polar.sectionPoint dim sample) := by
  constructor
  · rintro ⟨axis, unit, rotation, equal⟩
    obtain ⟨orthogonal, same⟩ := Polar.exists_axial_orthogonal (sectionAxis dim) axis
      ((sectionAxis_unit dim).trans unit.symm)
    refine ⟨rotation, orthogonal, ?_⟩
    rwa [← meridian_eq_section, FoldedOrbitSymmetries.act_meridian, same]
  · rintro ⟨rotation, orthogonal, equal⟩
    rw [← meridian_eq_section, FoldedOrbitSymmetries.act_meridian] at equal
    exact ⟨_, (Polar.norm_axial_orthogonal orthogonal _).trans (sectionAxis_unit dim), rotation, equal⟩

private theorem section_ray (point normalVec : Vec 4) (offset : ℝ) :
    Polar.sectionPoint dim (Round.normalPoint point normalVec offset) =
      Round.normalPoint (Polar.sectionPoint dim point) (Polar.sectionPoint dim normalVec) offset := by
  apply PiLp.ext
  intro index
  refine Fin.addCases (m := dim) (n := 6) (fun index => ?_) (fun index => ?_) index
  · by_cases zero : index = 0 <;> simp [Polar.sectionPoint, Round.normalPoint, Round.join, zero]
  · fin_cases index <;> simp [Polar.sectionPoint, Round.normalPoint, Round.join]

private theorem section_member (tube : SignedTube dim center normal) {beta label : ℝ}
    (inside : interior beta label) :
    Polar.sectionPoint dim (physicalPoint center beta label) ∈ Round.inSpace (surface dim center) :=
  PhysicalHeightSection.section_mem tube ⟨inside.1.1.le, inside.1.2.le⟩
    ⟨by linarith [inside.2.1, Real.pi_pos], inside.2.2.le⟩

theorem moved_displacement (tube : SignedTube dim center normal) (signed : SignedC2 dim center height)
    {beta label : ℝ} (inside : interior beta label) (rotation : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (orthogonal : Matrix.orthogonalGroup (Fin dim) ℝ) :
    let moved := act rotation orthogonal (Polar.sectionPoint dim (physicalPoint center beta label))
    Round.normalPoint moved (normal moved) (height moved) =
      act rotation orthogonal (Polar.sectionPoint dim (displacedSection dim center height beta label)) := by
  let move := Polar.actLinearIsometry rotation orthogonal
  let sample := Polar.sectionPoint dim (physicalPoint center beta label)
  have belongs := section_member tube inside
  have normalEq : normal sample = Polar.sectionPoint dim (compactNormal (physicalPoint center) beta label) := by
    simpa only [meridian_eq_section] using tube.sectionNormal _ _ inside _ (sectionAxis_unit dim)
  have normalMove : normal (move sample) = move (normal sample) := tube.rotatedNormal _ _ _ belongs
  have heightMove : height (move sample) = height sample := signed.rotated _ _ _ belongs
  change Round.normalPoint (move sample) (normal (move sample)) (height (move sample)) =
    move (Polar.sectionPoint dim (displacedSection dim center height beta label))
  rw [normalMove, heightMove, displacedSection, section_ray, ← normalEq]
  simp only [Round.normalPoint, map_add, map_smul, sectionHeight, sample]

theorem principal_image (tube : SignedTube dim center normal) (signed : SignedC2 dim center height)
    {base : PhysicalTubeTransfer.Parametrization dim} (covers : range base = surface dim center)
    (samples : PhysicalTubeTransfer.Samples (physicalPoint center) (fun source => (base source).val)) :
    principalSet dim (displacedSection dim center height) =
      (displacement normal height ∘ base) '' (half dim false ∪ half dim true) := by
  let plot := displacement normal height ∘ base
  let front := plot '' half dim false
  have front_iff (target : Vec (dim + 6)) : target ∈ front ↔
      ∃ beta label, interior beta label ∧ ∃ rotation orthogonal,
        target = act rotation orthogonal (Polar.sectionPoint dim (displacedSection dim center height beta label)) := by
    change target ∈ (displacement normal height ∘ base) '' half dim false ↔ _
    rw [image_comp, image_half (NeZero.pos dim) samples false]
    constructor
    · rintro ⟨point, ⟨beta, label, inside, member⟩, rfl⟩
      obtain ⟨rotation, orthogonal, equal⟩ := meridian_iff_moved.mp member
      refine ⟨beta, label, inside, rotation, orthogonal, ?_⟩
      rw [displacement, equal]
      exact moved_displacement tube signed inside rotation orthogonal
    · rintro ⟨beta, label, inside, rotation, orthogonal, rfl⟩
      have belongs := section_member tube inside
      have moved := mem_image_of_mem (act rotation orthogonal) belongs
      rw [show act rotation orthogonal '' Round.inSpace (surface dim center) = _ from
        tube.invariantImage rotation orthogonal] at moved
      obtain ⟨point, _, equal⟩ := moved
      refine ⟨point, ⟨beta, label, inside, meridian_iff_moved.mpr ⟨rotation, orthogonal, equal⟩⟩, ?_⟩
      rw [displacement, equal]
      exact moved_displacement tube signed inside rotation orthogonal
  have exchange : sigma '' (base '' half dim false) = base '' half dim true := by
    rw [image_half (NeZero.pos dim) samples false, image_half (NeZero.pos dim) samples true, reflected_half]
  have mirror : reflection dim '' front = plot '' half dim true := by
    change reflection dim '' ((displacement normal height ∘ base) '' half dim false) =
      (displacement normal height ∘ base) '' half dim true
    rw [image_comp, image_comp, ← exchange]
    simp only [image_image]
    apply image_congr
    intro source _
    exact displacement_reflected tube signed (covers ▸ mem_range_self source)
  change principalSet dim _ = plot '' (half dim false ∪ half dim true)
  rw [image_union, ← mirror]
  ext target
  constructor
  · rintro ⟨beta, label, inside, rotation, orthogonal, direct | reflected⟩
    · exact Or.inl ((front_iff _).mpr ⟨beta, label, inside, rotation, orthogonal, direct⟩)
    · exact Or.inr ⟨_, (front_iff _).mpr ⟨beta, label, inside, rotation, orthogonal, rfl⟩, reflected.symm⟩
  · rintro (direct | ⟨point, member, rfl⟩)
    · obtain ⟨beta, label, inside, rotation, orthogonal, equal⟩ := (front_iff _).mp direct
      exact ⟨beta, label, inside, rotation, orthogonal, Or.inl equal⟩
    · obtain ⟨beta, label, inside, rotation, orthogonal, rfl⟩ := (front_iff _).mp member
      exact ⟨beta, label, inside, rotation, orthogonal, Or.inr rfl⟩

end Cartan.PhysicalSlabPrincipalOrbitImage
