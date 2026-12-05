import Cartan.Spec.folded_doubled_inverse_ray_coordinates
import Cartan.Lib.FoldedDoubledReaderLaws

noncomputable section

open Set hiding image
open scoped ContDiff

namespace Cartan.Proof

open AngularCylinder FoldedDoubledRayAtlas FoldedDoubledConeInverse FoldedDoubledReaderLaws

theorem folded_doubled_inverse_ray_coordinates : Cartan.Spec.folded_doubled_inverse_ray_coordinates := by
  intro moving param positive buffered rows cap sectionMap buffer ray forward
  obtain ⟨reader⟩ := exists_reader positive buffered cap buffer forward
  let annulus : Set (Point 6) := {point | ‖point.2‖ ∈ Ioo (1 / 2 : ℝ) 2}
  have annulusOpen : IsOpen annulus := isOpen_Ioo.preimage continuous_snd.norm
  have unitInside : (1 : ℝ) ∈ Ioo (1 / 2 : ℝ) 2 := by constructor <;> norm_num
  have memAnnulus (point : Point 6) (unit : ‖point.2‖ = 1) : point ∈ annulus := by
    change ‖point.2‖ ∈ Ioo (1 / 2 : ℝ) 2
    rwa [unit]
  refine ⟨{
    tube := image ray ∩ annulus
    tube_open := reader.opened.inter annulusOpen
    distance := distance reader
    foot := foot reader
    smooth_distance := (distance_smooth reader).mono inter_subset_left
    smooth_foot := (foot_smooth reader).mono inter_subset_left
    foot_mem := fun _ member => foot_valid reader member.1
    angular_unit := fun _ member => gradient_unit reader positive buffered cap buffer forward member.1
    normalize := ?_
    reflect := ?_
    reads := ?_
    covers := fun _ member => unit_presentation reader positive buffered cap buffer forward member.1 }⟩
  · intro point member
    obtain ⟨nonzero,inside⟩ := normalized reader positive buffered cap buffer forward member.1
    have unit : ‖direction point.2‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) nonzero
    exact ⟨nonzero,inside,memAnnulus (point.1,direction point.2) unit⟩
  · intro point member
    obtain ⟨inside,even,mirror⟩ := reflect_reads reader forward member.1
    exact ⟨⟨inside,member.2⟩,even,mirror⟩
  · intro time label valid rotation height small input point
    have unit : ‖point.2‖ = 1 := unit_value positive buffered cap buffer forward time valid small rotation
    obtain ⟨inside,readEq⟩ := unit_reads reader time label small rotation
    have sourceUnit : ‖input‖ = 1 := FoldedDoubledRaySamples.source_unit rotation label
    have directionEq : direction input = input := by rw [direction,sourceUnit,inv_one,one_smul]
    change reader.read point = (time,input,height) at readEq
    exact ⟨⟨inside,memAnnulus point unit⟩,unit,congrArg (fun source : Source => source.2.2) readEq,
      by simp only [foot,readEq, directionEq]; rfl⟩

end Cartan.Proof
