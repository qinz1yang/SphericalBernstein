import Cartan.Lib.PhysicalEquatorSampleIsometry
import Cartan.Lib.PhysicalHeightSection

noncomputable section

open Set Matrix
open scoped Matrix.Norms.Frobenius

namespace Cartan.PhysicalEquatorEvenPullback

open PhysicalEquatorSampleIsometry PhysicalSignedTube PhysicalTubeTransfer PhysicalSectionRealization
  PhysicalDistanceHomotopy FoldedGraphPresentation

variable {dim : ℕ} [NeZero dim] {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)}
  {parametrize : Parametrization dim}

private theorem source_mirror (beta label : ℝ) : FoldedLabelReflection.mirror (sourceSection4 beta label) =
    sourceSection4 beta (-label) := by
  apply PiLp.ext
  intro index
  fin_cases index <;> simp [FoldedLabelReflection.mirror, sourceSection4, Round.appendReal, sourceSection]

set_option maxHeartbeats 1600000 in
theorem exists_pullback (tube : SignedTube dim center normal) (paramCont : Continuous parametrize)
    (image : range parametrize = surface dim center)
    (samples : Samples (physicalPoint center) (fun foot => (parametrize foot).val))
    (field : Height dim) (regular : ContinuousOn field (Round.inSpace (surface dim center)))
    (rotated : ∀ rot orth point, point ∈ Round.inSpace (surface dim center) → field (act rot orth point) = field point)
    (even : ∀ point ∈ Round.inSpace (surface dim center), field (reflection dim point) = field point) :
    ∃ lifted : Height dim, ContinuousOn lifted (Round.inSpace (Polar.equator dim)) ∧
      (∀ rot orth, ∀ point ∈ Round.inSpace (Polar.equator dim), lifted (act rot orth point) = lifted point) ∧
      (∀ point ∈ Round.inSpace (Polar.equator dim), lifted (reflection dim point) = lifted point) ∧
      (∀ foot, lifted (position dim foot) = field (parametrize foot).val) ∧
      ∀ beta label, interior beta label → EquatorChamber.profile dim lifted beta label = sectionHeight dim center field beta label := by
  let pulled := fun foot => field (parametrize foot).val
  let lifted := Function.extend (position dim) pulled (fun _ => 0)
  have iso : Isometry (position dim) := (horizontal dim).isometry.comp isometry_subtype_coe
  have agrees (foot : Sphere (dim + 4)) : lifted (position dim foot) = field (parametrize foot).val :=
    iso.injective.extend_apply pulled _ foot
  have member (foot : Sphere (dim + 4)) : (parametrize foot).val ∈ Round.inSpace (surface dim center) :=
    ⟨_, image ▸ mem_range_self foot, rfl⟩
  have cont : Continuous pulled := continuousOn_univ.mp (regular.comp
    (continuous_subtype_val.comp paramCont).continuousOn (fun foot _ => member foot))
  have liftCont : ContinuousOn lifted (Round.inSpace (Polar.equator dim)) := by
    rw [← position_range, ← image_univ, iso.isEmbedding.isInducing.continuousOn_image_iff]
    exact cont.continuousOn.congr (fun foot _ => agrees foot)
  have value (beta : ℝ) (hb : beta ∈ Icc 0 (Real.pi / 2)) (label : ℝ)
      (hl : label ∈ Icc (-(Real.pi / 6)) (Real.pi / 6)) (rot : specialOrthogonalGroup (Fin 3) ℝ)
      (axis : Vec dim) (unit : ‖axis‖ = 1) :
      lifted (act rot 1 (Folded.meridianPoint axis (sourceSection4 beta label))) = sectionHeight dim center field beta label := by
    let rep : Presentation dim := ⟨beta, hb, label, hl, axis, unit, rot⟩
    obtain ⟨foot, presents⟩ := exists_source rep
    have sourceEq : foot.val = sourceSample rot axis beta label := (PhysicalGraphSampling.presents_iff_sample rep foot).mp presents
    have sourcePos : position dim foot = act rot 1 (Folded.meridianPoint axis (sourceSection4 beta label)) := by
      change horizontal dim foot.val = _
      rw [sourceEq, horizontal_sample]
    have targetPos : (parametrize foot).val = act rot 1 (Folded.meridianPoint axis (physicalPoint center beta label)) :=
      samples beta hb label hl rot axis unit foot sourceEq
    rw [← sourcePos, agrees, targetPos]
    obtain ⟨orth, axisEq⟩ := Polar.exists_axial_orthogonal (sectionAxis dim) axis ((sectionAxis_unit dim).trans unit.symm)
    have orbit := FoldedOrbitSymmetries.act_meridian rot orth (sectionAxis dim) (physicalPoint center beta label)
    rw [axisEq, meridian_eq_section] at orbit
    exact orbit ▸ rotated rot orth _ (PhysicalHeightSection.section_mem tube hb hl)
  have present (point : Vec (dim + 6)) (hp : point ∈ Round.inSpace (Polar.equator dim)) :
      ∃ rep : Presentation dim, point = act rep.rotation 1 (Folded.meridianPoint rep.axis (sourceSection4 rep.beta rep.label)) := by
    rw [← position_range] at hp
    obtain ⟨foot, rfl⟩ := hp
    obtain ⟨rep, represents⟩ := exists_presentation (NeZero.pos dim) foot
    refine ⟨rep, ?_⟩
    change horizontal dim foot.val = _
    rw [(PhysicalGraphSampling.presents_iff_sample rep foot).mp represents, horizontal_sample]
  refine ⟨lifted, liftCont, ?_, ?_, agrees, ?_⟩
  · intro rot orth point hp
    obtain ⟨rep, rfl⟩ := present point hp
    rw [Polar.act_act, mul_one, FoldedOrbitSymmetries.act_meridian (rot * rep.rotation) orth]
    exact (value _ rep.beta_mem _ rep.label_mem _ _ ((Polar.norm_axial_orthogonal orth rep.axis).trans rep.axis_unit)).trans
      (value _ rep.beta_mem _ rep.label_mem _ _ rep.axis_unit).symm
  · intro point hp
    obtain ⟨rep, rfl⟩ := present point hp
    have negLabel : -rep.label ∈ Icc (-(Real.pi / 6)) (Real.pi / 6) :=
      ⟨by linarith [rep.label_mem.2], by linarith [rep.label_mem.1]⟩
    obtain ⟨reorder, reordered⟩ := FoldedReflectionBinding.reflected_meridian rep.axis (sourceSection4 rep.beta rep.label)
    rw [Polar.reflection_act, reordered, source_mirror, Polar.act_act, one_mul,
      value _ rep.beta_mem _ negLabel _ _ rep.axis_unit, value _ rep.beta_mem _ rep.label_mem _ _ rep.axis_unit]
    obtain ⟨rot, reflected⟩ := FoldedReflectionBinding.reflected_meridian (sectionAxis dim) (physicalPoint center rep.beta rep.label)
    rw [← PhysicalGraphSampling.point_neg, meridian_eq_section, meridian_eq_section] at reflected
    exact (rotated rot 1 _ (PhysicalHeightSection.section_mem tube rep.beta_mem negLabel)).symm.trans
      (reflected ▸ even _ (PhysicalHeightSection.section_mem tube rep.beta_mem rep.label_mem))
  · intro beta label hin
    have hb : beta ∈ Icc 0 (Real.pi / 2) := ⟨hin.1.1.le, hin.1.2.le⟩
    have hl : label ∈ Icc (-(Real.pi / 6)) (Real.pi / 6) := ⟨by linarith [hin.2.1, Real.pi_pos], hin.2.2.le⟩
    change lifted (Polar.sectionPoint dim (sourceSection4 beta label)) = _
    simpa only [action_identity, meridian_eq_section] using value beta hb label hl 1 (sectionAxis dim) (sectionAxis_unit dim)

end Cartan.PhysicalEquatorEvenPullback
