import Cartan.Lib.PhysicalDistanceHomotopy
import Cartan.Lib.PhysicalChamberOrbitSigns
import Cartan.Lib.PolarSectionBlocks

noncomputable section

open Set Manifold
open scoped ContDiff Manifold

namespace Cartan.PhysicalDistanceVariationExtension

open PhysicalDistanceHomotopy PhysicalSectionRealization PhysicalChamberForms

theorem normal_extension {dim : ℕ} [NeZero dim] {center : PhysicalCenter}
    {normal : Vec (dim + 6) → Vec (dim + 6)} (tube : PhysicalSignedTube.SignedTube dim center normal) :
    ∃ extension : ℝ × ℝ → Vec 4, ContDiff ℝ 3 extension ∧ ∀ pair ∈ chamber,
      extension pair = compactNormal (physicalPoint center) pair.1 pair.2 := by
  obtain ⟨parametrize, _, _, realizes, regular, _⟩ := tube.parametrization
  refine ⟨fun pair => readSection dim (normal (parametrize (sourceFoot dim pair)).val), ?_, ?_⟩
  · apply contMDiff_iff_contDiff.mp
    exact ((readSection_smooth dim).of_le (by norm_num)).contMDiff.comp <|
      regular.comp ((sourceFoot_smooth dim).of_le (by norm_num))
  · intro pair member
    have inBox := PhysicalChamberOrbitSigns.mem_box member
    have foot := realizes pair.1 inBox.1 pair.2 inBox.2 1 (sectionAxis dim) (sectionAxis_unit dim)
      (sourceFoot dim pair) rfl
    change readSection dim (normal (parametrize (sourceFoot dim pair)).val) = _
    rw [foot, action_identity, tube.sectionNormal _ _ member _ (sectionAxis_unit dim),
      meridian_eq_section, read_sectionPoint]

theorem displaced_extension {dim : ℕ} [NeZero dim] {center : PhysicalCenter}
    {normal : Vec (dim + 6) → Vec (dim + 6)} (tube : PhysicalSignedTube.SignedTube dim center normal)
    {height test : Height dim} (heightReg : ContDiff ℝ 2 height) (testReg : ContDiff ℝ 2 test) :
    ∃ plot : ℝ × (ℝ × ℝ) → Vec 4, ContDiff ℝ 2 plot ∧ ∀ step pair, pair ∈ chamber →
      plot (step, pair) = displacedSection dim center (height + step • test) pair.1 pair.2 := by
  obtain ⟨pos, posReg, agrees⟩ := section_extension tube
  obtain ⟨nor, norReg, norEq⟩ := normal_extension tube
  let sample := fun pair => Polar.sectionPoint dim (pos pair)
  let angle := fun arg : ℝ × (ℝ × ℝ) => height (sample arg.2) + arg.1 * test (sample arg.2)
  have sampleReg : ContDiff ℝ 2 sample := ((Polar.contDiff_sectionPoint dim).of_le (by decide)).comp
    (posReg.of_le (by norm_num))
  have angleReg : ContDiff ℝ 2 angle := ((heightReg.comp sampleReg).comp contDiff_snd).add
    (contDiff_fst.mul ((testReg.comp sampleReg).comp contDiff_snd))
  refine ⟨fun arg => Round.normalPoint (pos arg.2) (nor arg.2) (angle arg), ?_, ?_⟩
  · exact (angleReg.cos.smul ((posReg.of_le (by norm_num)).comp contDiff_snd)).add
      (angleReg.sin.smul ((norReg.of_le (by norm_num)).comp contDiff_snd))
  · intro step pair member
    have inBox := PhysicalChamberOrbitSigns.mem_box member
    simp only [angle, sample, displacedSection, sectionHeight, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      agrees pair.1 inBox.1 pair.2 inBox.2, norEq pair member]

end Cartan.PhysicalDistanceVariationExtension
