import Cartan.Spec.physical_short_positive_orbit_identification
import Cartan.Lib.PhysicalDistanceSectionNormal
import Cartan.Lib.PhysicalGraphPlacement
import Cartan.Lib.PhysicalOffsetSampleCoordinates
import Cartan.Lib.PhysicalSignedTestExtension

noncomputable section

open Set

namespace Cartan.Proof

open PhysicalSignedTube PhysicalDistanceHomotopy PhysicalGraphPlacement PhysicalOffsetSampleCoordinates
open PhysicalChamberForms PhysicalSectionRealization FoldedEndpointOrbits

private theorem positive_displaced_placement {dim : ℕ} [NeZero dim] {center : PhysicalCenter}
    {normal : Vec (dim + 6) → Vec (dim + 6)} {height : Height dim}
    (tube : SignedTube dim center normal) (signed : SignedC2 dim center height)
    {site : ℝ × ℝ} (inside : site ∈ chamber) (rotation : FoldedGraphDiagonal.Rotation)
    (axis : Vec dim) (unit : ‖axis‖ = 1) :
    let base := place rotation axis unit (physicalPoint center site.1 site.2)
    Round.normalPoint base (normal base) (height base) =
      place rotation axis unit (displacedSection dim center height site.1 site.2) := by
  let point := physicalPoint center site.1 site.2
  let direction := compactNormal (physicalPoint center) site.1 site.2
  have onCenter : Folded.meridianPoint (sectionAxis dim) point ∈ Round.inSpace (surface dim center) := by
    rw [meridian_eq_section]
    exact (PhysicalDistanceSectionNormal.section_data tube inside).1
  obtain ⟨orthogonal, sends⟩ := Polar.exists_axial_orthogonal (sectionAxis dim) axis
    ((sectionAxis_unit dim).trans unit.symm)
  have move (sample : Vec 4) : act rotation orthogonal (Folded.meridianPoint (sectionAxis dim) sample) =
      place rotation axis unit sample := by
    change _ = act rotation 1 (Folded.meridianPoint axis sample)
    rw [FoldedOrbitSymmetries.act_meridian, sends]
  have height_eq : height (place rotation axis unit point) = sectionHeight dim center height site.1 site.2 := by
    rw [← move, signed.rotated _ _ _ onCenter]
    exact congrArg height (meridian_eq_section dim point)
  have normal_eq : normal (place rotation axis unit point) = place rotation axis unit direction := by
    rw [← move point, tube.rotatedNormal _ _ _ onCenter,
      tube.sectionNormal _ _ inside _ (sectionAxis_unit dim)]
    exact move direction
  change Round.normalPoint (place rotation axis unit point) _ _ = place rotation axis unit
    (Round.normalPoint point direction (sectionHeight dim center height site.1 site.2))
  rw [normal_eq, height_eq]
  simp only [Round.normalPoint, map_add, map_smul]

private theorem positive_sample_site {dim : ℕ} (rotation : FoldedGraphDiagonal.Rotation)
    {axis : Vec dim} (unit : ‖axis‖ = 1) {site : ℝ × ℝ} (inside : site ∈ chamber) :
    PhysicalSignedTestExtension.decode (PhysicalGraphHeight.site (sampleFoot rotation unit site).val) = site := by
  change PhysicalSignedTestExtension.decode (PhysicalGraphHeight.site (sourceSample rotation axis site.1 site.2)) = site
  rw [PhysicalGraphHeight.site_sample]
  exact PhysicalSignedTestExtension.decode_sample (PhysicalChamberOrbitSigns.mem_box inside) inside.1.1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem physical_short_positive_orbit_identification : Cartan.Spec.physical_short_positive_orbit_identification := by
  intro dim center normal small tube height signed short
  let : NeZero dim := ⟨by omega⟩
  obtain ⟨parametrize, _, image_eq, realizes, _, injective, _⟩ := tube.parametrization
  have base_sample (site : ℝ × ℝ) (inside : site ∈ chamber) (rotation : FoldedGraphDiagonal.Rotation)
      (axis : Vec dim) (unit : ‖axis‖ = 1) : (parametrize (sampleFoot rotation unit site)).val =
      place rotation axis unit (physicalPoint center site.1 site.2) := by
    have boxed := PhysicalChamberOrbitSigns.mem_box inside
    exact realizes _ boxed.1 _ boxed.2 rotation axis unit _ rfl
  have displaced_sample (site : ℝ × ℝ) (inside : site ∈ chamber) (rotation : FoldedGraphDiagonal.Rotation)
      (axis : Vec dim) (unit : ‖axis‖ = 1) :
      rayMap parametrize normal (sampleFoot rotation unit site, height (parametrize (sampleFoot rotation unit site)).val) =
      place rotation axis unit (displacedSection dim center height site.1 site.2) := by
    change Round.normalPoint (parametrize (sampleFoot rotation unit site)).val _ _ = _
    rw [base_sample site inside rotation axis unit]
    exact positive_displaced_placement tube signed inside rotation axis unit
  have in_slab (foot : Sphere (dim + 4)) : (foot, height (parametrize foot).val) ∈
      (univ : Set (Sphere (dim + 4))) ×ˢ Icc (-(1 / 1024 : ℝ)) (1 / 1024) := by
    exact ⟨mem_univ _, abs_le.mp (short _ ⟨parametrize foot, image_eq ▸ mem_range_self _, rfl⟩).le⟩
  constructor
  · ext target
    constructor
    · rintro ⟨_, ⟨base, ⟨beta, label, inside, axis, unit, rotation, base_eq⟩, rfl⟩, target_eq⟩
      refine ⟨beta, label, inside, axis, unit, rotation, ?_⟩
      rw [← target_eq, base_eq]
      exact positive_displaced_placement tube signed (site := (beta, label)) inside rotation axis unit
    · rintro ⟨beta, label, inside, axis, unit, rotation, target_eq⟩
      let foot := sampleFoot rotation unit (beta, label)
      refine ⟨(parametrize foot).val, ⟨parametrize foot, ⟨beta, label, inside, axis, unit, rotation,
        base_sample (beta, label) inside rotation axis unit⟩, rfl⟩, ?_⟩
      exact (displaced_sample (beta, label) inside rotation axis unit).trans target_eq.symm
  · intro first first_in second second_in distinct
    apply Set.disjoint_left.mpr
    rintro target ⟨axis, unit, rotation, first_eq⟩ ⟨otherAxis, otherUnit, otherRotation, second_eq⟩
    have same_ray := (displaced_sample first first_in rotation axis unit).trans
      (first_eq.symm.trans (second_eq.trans (displaced_sample second second_in otherRotation otherAxis otherUnit).symm))
    have same := injective (in_slab (sampleFoot rotation unit first))
      (in_slab (sampleFoot otherRotation otherUnit second)) same_ray
    have decoded := congrArg (fun pair : Sphere (dim + 4) × ℝ =>
      PhysicalSignedTestExtension.decode (PhysicalGraphHeight.site pair.1.val)) same
    exact distinct ((positive_sample_site rotation unit first_in).symm.trans
      (decoded.trans (positive_sample_site otherRotation otherUnit second_in)))

end Cartan.Proof
