import Cartan.Lib.PhysicalSectionDistanceSupport
import Cartan.Lib.PhysicalSectionRealization

noncomputable section

open Set Manifold
open scoped ContDiff InnerProductSpace Manifold

namespace Cartan.PhysicalBaseMeridianRestriction

open PhysicalSectionRealization PhysicalTubeTransfer PhysicalSectionDistanceSupport

variable {dim : ℕ} [NeZero dim] {center : PhysicalCenter} {base : Parametrization dim} {normal : AmbientField dim}

theorem samples_realize {field : Field (Vec 4)} {values : Sphere (dim + 4) → Vec (dim + 6)}
    (sample : Samples field values) {pair : ℝ × ℝ} (inside : pair ∈ domain) :
    values (sourceFoot dim pair) = Polar.sectionPoint dim (field pair.1 pair.2) := by
  rw [sample pair.1 inside.1 pair.2 inside.2 1 (sectionAxis dim) (sectionAxis_unit dim) (sourceFoot dim pair) rfl,
    action_identity, meridian_eq_section]

theorem section_extension (frame : BaseFrame dim center base normal) :
    ∃ point normalField : (ℝ × ℝ) → Vec 4, ContDiff ℝ 4 point ∧ ContDiff ℝ 4 normalField ∧
      ∀ pair ∈ domain, (point pair, normalField pair) = frameAt center pair := by
  refine ⟨fun pair => readSection dim (base (sourceFoot dim pair)).val,
    fun pair => readSection dim (normal (base (sourceFoot dim pair)).val), ?_, ?_, ?_⟩
  · apply contMDiff_iff_contDiff.mp
    exact (readSection_smooth dim).contMDiff.comp <| (contMDiff_coe_sphere (n := dim + 5) (E := Vec (dim + 6))).comp <|
      (frame.embedded.contMDiff.of_le (by norm_num)).comp (sourceFoot_smooth dim)
  · apply contMDiff_iff_contDiff.mp
    exact (readSection_smooth dim).contMDiff.comp <| (frame.smoothNormal.of_le (by norm_num)).comp (sourceFoot_smooth dim)
  · intro pair inside
    have point := samples_realize frame.pointSamples inside
    have vec := samples_realize frame.normalSamples inside
    apply Prod.ext
    · exact (congrArg (readSection dim) point).trans (read_sectionPoint ..)
    · exact (congrArg (readSection dim) vec).trans (read_sectionPoint ..)

theorem source_eq_of_frame_eq (frame : BaseFrame dim center base normal) {left right : ℝ × ℝ}
    (hl : left ∈ domain) (hr : right ∈ domain) (eq : (frameAt center left).1 = (frameAt center right).1) :
    source left = source right := by
  have hp := samples_realize frame.pointSamples hl
  have hq := samples_realize frame.pointSamples hr
  change (base (sourceFoot dim left)).val = Polar.sectionPoint dim (frameAt center left).1 at hp
  change (base (sourceFoot dim right)).val = Polar.sectionPoint dim (frameAt center right).1 at hq
  have feet := frame.embedded.isEmbedding.injective (Subtype.ext (hp.trans ((congrArg _ eq).trans hq.symm)))
  have same := congrArg Subtype.val feet
  change PhysicalSignedTube.sourceSample 1 (sectionAxis dim) left.1 left.2 =
    PhysicalSignedTube.sourceSample 1 (sectionAxis dim) right.1 right.2 at same
  simp only [source_identity] at same
  have first := congrArg (fun point : Vec (dim + 5) => point (Fin.natAdd dim 0)) same
  have second := congrArg (fun point : Vec (dim + 5) => point (Fin.natAdd dim 1)) same
  have third := congrArg (fun point : Vec (dim + 5) => point (Fin.castAdd 5 (0 : Fin dim))) same
  ext index
  fin_cases index
  · simpa [source, sourceSection, Round.join] using first
  · simpa [source, sourceSection, Round.join] using second
  · simpa [source, sourceSection, Round.join, sectionAxis] using third

theorem ordered_from_distances (frame : BaseFrame dim center base normal) (check : baseChord dim center)
    {dist : (ℝ × ℝ) → (ℝ × ℝ) → ℝ} (hd : SectionDistances center dim dist) : OrderedSupport center := by
  apply ordered_support check hd
  intro anchor ha target ht eq
  have equal := source_eq_of_frame_eq frame ht ha eq
  have upper := hd.sourceComparison anchor ha target ht
  rw [equal] at upper
  simpa using upper

end Cartan.PhysicalBaseMeridianRestriction
