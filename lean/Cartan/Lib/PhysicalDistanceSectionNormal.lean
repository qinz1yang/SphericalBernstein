import Cartan.Lib.PhysicalSectionRealization

noncomputable section

open Set Manifold
open scoped ContDiff Manifold

namespace Cartan.PhysicalDistanceSectionNormal

open PhysicalSignedTube PhysicalSectionRealization

theorem section_data {dim : ℕ} [NeZero dim] {center : PhysicalCenter}
    {normal : Vec (dim + 6) → Vec (dim + 6)} (tube : SignedTube dim center normal)
    {beta label : ℝ} (member : interior beta label) :
    Polar.sectionPoint dim (physicalPoint center beta label) ∈ Round.inSpace (surface dim center) ∧
    ContDiffAt ℝ 3 (Function.uncurry (compactNormal (physicalPoint center))) (beta, label) := by
  obtain ⟨parametrize, _, image, realizes, smoothNormal, _⟩ := tube.parametrization
  have point_eq (pair : ℝ × ℝ) (inside : interior pair.1 pair.2) :
      (parametrize (sourceFoot dim pair)).val = Polar.sectionPoint dim (physicalPoint center pair.1 pair.2) := by
    rw [realizes pair.1 ⟨inside.1.1.le, inside.1.2.le⟩ pair.2
      ⟨by linarith [inside.2.1, Real.pi_pos], inside.2.2.le⟩ 1 (sectionAxis dim)
      (sectionAxis_unit dim) (sourceFoot dim pair) rfl, action_identity, meridian_eq_section]
  constructor
  · exact ⟨parametrize (sourceFoot dim (beta, label)), image ▸ mem_range_self _, point_eq _ member⟩
  · have extension : ContDiff ℝ 3 (fun pair => readSection dim (normal (parametrize (sourceFoot dim pair)).val)) := by
      apply contMDiff_iff_contDiff.mp
      exact ((readSection_smooth dim).of_le (by decide : (3 : WithTop ℕ∞) ≤ 4)).contMDiff.comp
        (smoothNormal.comp ((sourceFoot_smooth dim).of_le (by decide)))
    apply extension.contDiffAt.congr_of_eventuallyEq
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds (show (beta, label) ∈ PhysicalChamberForms.chamber from member)] with pair inside
    change compactNormal (physicalPoint center) pair.1 pair.2 = _
    rw [point_eq pair inside, ← meridian_eq_section,
      tube.sectionNormal pair.1 pair.2 inside (sectionAxis dim) (sectionAxis_unit dim),
      meridian_eq_section, read_sectionPoint]

end Cartan.PhysicalDistanceSectionNormal
