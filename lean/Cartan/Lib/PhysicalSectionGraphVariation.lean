import Cartan.Lib.PhysicalChamberOrbitSigns
import Cartan.Lib.PhysicalDistanceHomotopy
import Cartan.Lib.PolarSectionBlocks
import Cartan.Lib.NormalTubeLocal

noncomputable section

open Set Manifold Metric
open scoped ContDiff Manifold

namespace Cartan.PhysicalSectionGraphVariation

open PhysicalSignedTube PhysicalSectionRealization PhysicalDistanceHomotopy PhysicalChamberForms

variable {dim : ℕ} [NeZero dim] {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)}

theorem compactNormal_extension (tube : SignedTube dim center normal) :
    ∃ extension : ℝ × ℝ → Vec 4, ContDiff ℝ 3 extension ∧
      ∀ pair ∈ chamber, extension pair = compactNormal (physicalPoint center) pair.1 pair.2 := by
  obtain ⟨parametrize, _, _, realizes, regular, _⟩ := tube.parametrization
  refine ⟨fun pair => readSection dim (normal (parametrize (sourceFoot dim pair)).val), ?_, ?_⟩
  · apply contMDiff_iff_contDiff.mp
    exact ((readSection_smooth dim).of_le (by decide)).contMDiff.comp
      (regular.comp ((sourceFoot_smooth dim).of_le (by decide)))
  · intro pair member
    have box := PhysicalChamberOrbitSigns.mem_box member
    have foot := realizes pair.1 box.1 pair.2 box.2 1 (sectionAxis dim) (sectionAxis_unit dim)
      (sourceFoot dim pair) rfl
    dsimp only
    rw [foot, action_identity, tube.sectionNormal _ _ member _ (sectionAxis_unit dim),
      meridian_eq_section, read_sectionPoint]

theorem sectionPoint_normalPoint (dim : ℕ) (point velocity : Vec 4) (amount : ℝ) :
    Polar.sectionPoint dim (Round.normalPoint point velocity amount) =
      Round.normalPoint (Polar.sectionPoint dim point) (Polar.sectionPoint dim velocity) amount := by
  apply PiLp.ext
  intro index
  refine Fin.addCases (m := dim) (n := 6) (fun slot => ?_) (fun slot => ?_) index
  · by_cases zero : slot.val = 0 <;> simp [Polar.sectionPoint, Round.join, Round.normalPoint, zero]
  · fin_cases slot <;> simp [Polar.sectionPoint, Round.join, Round.normalPoint]

theorem sectionPoint_displaced (tube : SignedTube dim center normal) (height : Height dim)
    {beta label : ℝ} (member : interior beta label) :
    Polar.sectionPoint dim (displacedSection dim center height beta label) =
      let foot := Polar.sectionPoint dim (physicalPoint center beta label)
      Round.normalPoint foot (normal foot) (height foot) := by
  have agrees := tube.sectionNormal beta label member (sectionAxis dim) (sectionAxis_unit dim)
  rw [meridian_eq_section, meridian_eq_section] at agrees
  simp only [displacedSection, sectionPoint_normalPoint, sectionHeight, agrees]

theorem displaced_mem_graph (tube : SignedTube dim center normal) (height : Height dim)
    {beta label : ℝ} (member : interior beta label) :
    Polar.sectionPoint dim (displacedSection dim center height beta label) ∈
      Round.inSpace (Round.graph (surface dim center) normal height) := by
  obtain ⟨parametrize, _, covers, realizes, _⟩ := tube.parametrization
  have box := PhysicalChamberOrbitSigns.mem_box (pair := (beta, label)) member
  have foot := realizes beta box.1 label box.2 1 (sectionAxis dim) (sectionAxis_unit dim)
    (sourceFoot dim (beta, label)) rfl
  rw [action_identity, meridian_eq_section] at foot
  let base := parametrize (sourceFoot dim (beta, label))
  have baseMem : base.val ∈ Round.inSpace (surface dim center) :=
    ⟨base, covers ▸ mem_range_self _, rfl⟩
  rw [sectionPoint_displaced tube height member]
  dsimp only
  rw [← foot]
  have unit := tube.unit _ baseMem
  refine ⟨⟨_, mem_sphere_zero_iff_norm.mpr (NormalTube.norm_normalPoint
    (mem_sphere_zero_iff_norm.mp base.property) unit.1 unit.2 _)⟩, ⟨_, baseMem, rfl⟩, rfl⟩

theorem variation_extension (tube : SignedTube dim center normal) {height test : Height dim}
    (heightReg : ContDiff ℝ 2 height) (testReg : ContDiff ℝ 2 test) :
    ∃ family : ℝ × (ℝ × ℝ) → Vec 4, ContDiff ℝ 2 family ∧ ∀ step : ℝ, ∀ pair ∈ chamber,
      family (step, pair) = displacedSection dim center (height + step • test) pair.1 pair.2 := by
  obtain ⟨point, pointReg, pointEq⟩ := section_extension tube
  obtain ⟨velocity, velocityReg, velocityEq⟩ := compactNormal_extension tube
  let site : ℝ × (ℝ × ℝ) → Vec (dim + 6) := fun data => Polar.sectionPoint dim (point data.2)
  let amount : ℝ × (ℝ × ℝ) → ℝ := fun data => height (site data) + data.1 * test (site data)
  refine ⟨fun data => Round.normalPoint (point data.2) (velocity data.2) (amount data), ?_, ?_⟩
  · have base : ContDiff ℝ 2 (fun data : ℝ × (ℝ × ℝ) => point data.2) :=
      (pointReg.of_le (by decide)).comp contDiff_snd
    have speed : ContDiff ℝ 2 (fun data : ℝ × (ℝ × ℝ) => velocity data.2) :=
      (velocityReg.of_le (by decide)).comp contDiff_snd
    have siteReg : ContDiff ℝ 2 site := ((Polar.contDiff_sectionPoint dim).of_le (by simp)).comp base
    have amountReg : ContDiff ℝ 2 amount := (heightReg.comp siteReg).add (contDiff_fst.mul (testReg.comp siteReg))
    exact (amountReg.cos.smul base).add (amountReg.sin.smul speed)
  · intro step pair member
    have box := PhysicalChamberOrbitSigns.mem_box member
    dsimp [amount, site, displacedSection, sectionHeight]
    rw [pointEq pair.1 box.1 pair.2 box.2, velocityEq pair member]

end Cartan.PhysicalSectionGraphVariation
