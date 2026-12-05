import Cartan.Lib.PhysicalGraphMeridianFrame

noncomputable section

open Set Manifold InnerProductSpace
open scoped ContDiff Manifold Topology Matrix.Norms.Frobenius InnerProductSpace

namespace Cartan.PhysicalGraphClosedPairing

open PhysicalTubeTransfer PhysicalGraphSampling PhysicalGraphHeight PhysicalTubeGraphEmbedding PhysicalTubeDefiningFunction
  PhysicalTubeGradientNormal PhysicalFrameOrbitTransport PhysicalSectionRealization PhysicalGraphMeridianFrame FoldedGraphPresentation
  PhysicalGraphPlacement Round

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

variable {dim : ℕ} [NeZero dim] {center : PhysicalCenter} {base : Parametrization dim} {baseNormal : AmbientField dim}
    (frame : BaseFrame dim center base baseNormal) (bounds : baseBounds dim center) {radius : ℝ} {level : Vec (dim+6) → ℝ}
    (data : Defines base baseNormal radius (height center) level) (small : ∀ source : Sphere (dim+4), |height center source| < radius)

include bounds data small in
theorem reflect_on_graph (source : Sphere (dim+4)) :
    field level (reflection dim (PhysicalGraphMeridianFrame.graph frame source).val) =
      -reflection dim (field level (PhysicalGraphMeridianFrame.graph frame source).val) := by
  have eqn := field_transport data (by norm_num : |(-1:ℝ)| = 1)
    (reflected (Nat.pos_of_ne_zero (NeZero.ne dim)) frame bounds) source (small source)
  rw [neg_one_smul] at eqn; exact eqn

private theorem move_meridian (rotation : FoldedGraphDiagonal.Rotation) (axis : Vec dim) (unit : ‖axis‖ = 1) :
    ∃ orthogonal, ∀ sample : Vec 4, Polar.actLinearIsometry rotation orthogonal (canonical dim sample) = place rotation axis unit sample := by
  obtain ⟨orthogonal, same⟩ := Polar.exists_axial_orthogonal (sectionAxis dim) axis ((sectionAxis_unit dim).trans unit.symm)
  refine ⟨orthogonal, fun sample => ?_⟩
  change act rotation orthogonal (Folded.meridianPoint (sectionAxis dim) sample) = act rotation 1 (Folded.meridianPoint axis sample)
  rw [FoldedOrbitSymmetries.act_meridian, same]

include frame bounds data small in
theorem place_field {beta label : ℝ} (hb : beta ∈ Icc 0 (Real.pi/2)) (hl : label ∈ Icc (-(Real.pi/6)) (Real.pi/6))
    (rotation : FoldedGraphDiagonal.Rotation) (orthogonal : Matrix.orthogonalGroup (Fin dim) ℝ) :
    let motion := Polar.actLinearIsometry rotation orthogonal
    let target := canonical dim (physicalPoint center beta label)
    field level (motion target) = motion (field level target) := by
  have eqn := rotate_on_graph frame bounds data small (sourceFoot dim (beta,label)) rotation orthogonal
  rw [show (PhysicalGraphMeridianFrame.graph frame (sourceFoot dim (beta,label))).val = _ from canonical_graph frame bounds hb hl] at eqn
  exact eqn

include frame bounds data small in
theorem section_normal (checked : physicalBounds dim center) {beta label : ℝ} (member : interior beta label)
    (axis : Vec dim) (unit : ‖axis‖ = 1) :
    field level (Folded.meridianPoint axis (physicalPoint center beta label)) =
      Folded.meridianPoint axis (compactNormal (physicalPoint center) beta label) := by
  obtain ⟨orthogonal, motion⟩ := move_meridian 1 axis unit
  have transfer (vec : Vec 4) : Polar.actLinearIsometry 1 orthogonal (canonical dim vec) = Folded.meridianPoint axis vec :=
    (motion vec).trans (action_identity _)
  rw [← transfer, ← transfer, place_field frame bounds data small ⟨member.1.1.le, member.1.2.le⟩
    ⟨by linarith [member.2.1, Real.pi_pos], member.2.2.le⟩, canonical_normal frame bounds checked data small member]

def paired (source : Sphere (dim+4)) : ℝ := inner ℝ (field level (PhysicalGraphMeridianFrame.graph frame source).val)
  (normalDirection (base source).val (baseNormal (base source).val) (height center source))

def sectionPair (center : PhysicalCenter) (level : Vec (dim+6) → ℝ) (beta label : ℝ) :=
  inner ℝ (field level (canonical dim (physicalPoint center beta label))) (canonical dim (sectionRay center beta label))

include bounds data small in
theorem paired_sample (rep : Presentation dim) {source : Sphere (dim+4)} (present : Presents rep source) :
    paired frame (level := level) source = sectionPair center level rep.beta rep.label := by
  obtain ⟨orthogonal, motion⟩ := move_meridian rep.rotation rep.axis rep.axis_unit
  have gsample := graph_samples frame bounds _ rep.beta_mem _ rep.label_mem _ _ rep.axis_unit _ ((presents_iff_sample rep source).mp present)
  change (PhysicalGraphMeridianFrame.graph frame source).val = place rep.rotation rep.axis rep.axis_unit _ at gsample
  unfold paired sectionPair
  rw [gsample, sample_ray frame bounds rep present, ← motion, ← motion, place_field frame bounds data small rep.beta_mem rep.label_mem,
    LinearIsometry.inner_map_map]

include bounds in
theorem canonical_pair {beta label : ℝ} (hb : beta ∈ Icc 0 (Real.pi/2)) (hl : label ∈ Icc (-(Real.pi/6)) (Real.pi/6)) :
    paired frame (level := level) (sourceFoot dim (beta,label)) = sectionPair center level beta label := by
  unfold paired sectionPair
  rw [canonical_ray frame bounds hb hl]
  exact congrArg (fun vec => inner ℝ (field level vec) _) (canonical_graph frame bounds hb hl)

private theorem ray_neg (center : PhysicalCenter) (beta label : ℝ) :
    sectionRay center beta (-label) = -FoldedLabelReflection.mirror (sectionRay center beta label) := by
  have mirrorNeg (vec : Vec 4) : FoldedLabelReflection.mirror (-vec) = -FoldedLabelReflection.mirror vec := by
    simpa only [neg_one_smul] using FoldedLabelReflection.mirror_smul (-1) vec
  simp only [sectionRay, normalDirection, physicalFrame, FoldedLabelReflection.frame_neg, angle_neg, Real.cos_neg,
    Real.sin_neg, neg_neg, neg_smul, smul_neg, mirrorNeg, FoldedLabelReflection.mirror_add, FoldedLabelReflection.mirror_smul, neg_add_rev]
  abel

include frame bounds data small in
theorem sectionPair_even {beta label : ℝ} (hb : beta ∈ Icc 0 (Real.pi/2)) (hl : label ∈ Icc (-(Real.pi/6)) (Real.pi/6)) :
    sectionPair center level beta (-label) = sectionPair center level beta label := by
  obtain ⟨rotation, same⟩ := uniform_reorder
  let turn := Polar.actLinearIsometry (dim := dim) rotation 1
  let old := canonical dim (physicalPoint center beta label)
  let next := canonical dim (physicalPoint center beta (-label))
  have pointEq : turn next = reflection dim old := by
    change turn (canonical dim (physicalPoint center beta (-label))) = reflection dim old
    rw [point_neg]
    exact (same _ _).symm
  have turnRay : turn (canonical dim (sectionRay center beta (-label))) = -reflection dim (canonical dim (sectionRay center beta label)) := by
    rw [ray_neg, map_neg, map_neg]; exact congrArg Neg.neg (same _ _).symm
  have negMember : -label ∈ Icc (-(Real.pi/6)) (Real.pi/6) := ⟨by linarith [hl.2], by linarith [hl.1]⟩
  have turnField : turn (field level next) = -reflection dim (field level old) := by
    have transformed : field level (turn next) = turn (field level next) := place_field frame bounds data small hb negMember rotation 1
    rw [← transformed, pointEq]
    have mirrored := reflect_on_graph frame bounds data small (sourceFoot dim (beta,label))
    rwa [show (PhysicalGraphMeridianFrame.graph frame (sourceFoot dim (beta,label))).val = old from canonical_graph frame bounds hb hl] at mirrored
  change inner ℝ (field level next) _ = inner ℝ (field level old) _
  rw [← turn.inner_map_map, turnField, turnRay, inner_neg_neg, LinearIsometryEquiv.inner_map_map]

include bounds data small in
theorem paired_bound (checked : physicalBounds dim center) (tube : TubeCoordinates (range base) baseNormal radius)
    (source : Sphere (dim+4)) : 3/4 ≤ paired frame (level := level) source := by
  have reg := normal_embedding frame.toNormalEmbedding tube data ((height_smooth bounds).of_le (by norm_num)) small
  have cs : Continuous (@height dim center) := (height_smooth bounds).continuous
  have cont : Continuous (paired frame (level := level)) := reg.smoothNormal.continuous.inner
    (((Real.continuous_sin.comp cs).neg.smul (continuous_subtype_val.comp frame.embedded.contMDiff.continuous)).add
      ((Real.continuous_cos.comp cs).smul frame.smoothNormal.continuous))
  let onSection := paired frame (level := level) ∘ sourceFoot dim
  have bound : ∀ pair ∈ PhysicalGraphHeight.chamber, 3/4 ≤ onSection pair := by
    rintro ⟨beta,label⟩ member
    have interiorMem : interior beta label := member
    have hb : beta ∈ Icc 0 (Real.pi/2) := ⟨member.1.1.le, member.1.2.le⟩
    have hl : label ∈ Icc (-(Real.pi/6)) (Real.pi/6) := ⟨by linarith [member.2.1, Real.pi_pos], member.2.2.le⟩
    change 3/4 ≤ paired frame (level := level) (sourceFoot dim (beta,label))
    rw [canonical_pair frame bounds hb hl, sectionPair, canonical_normal frame bounds checked data small interiorMem,
      LinearIsometry.inner_map_map]
    exact (normal_pairing_interior checked interiorMem).le
  obtain ⟨rep, present⟩ := exists_presentation (Nat.pos_of_ne_zero (NeZero.ne dim)) source
  rw [paired_sample frame bounds data small rep present]
  have mem : (rep.beta, |rep.label|) ∈ closure PhysicalGraphHeight.chamber := by
    rw [chamber_closure]; exact ⟨rep.beta_mem, abs_nonneg _, abs_le.mpr rep.label_mem⟩
  have estimate := le_on_closure bound continuousOn_const (cont.comp (sourceFoot_smooth dim).continuous).continuousOn mem
  have inside : |rep.label| ∈ Icc (-(Real.pi/6)) (Real.pi/6) :=
    ⟨by linarith [abs_nonneg rep.label, Real.pi_pos], abs_le.mpr rep.label_mem⟩
  change 3/4 ≤ paired frame (level := level) (sourceFoot dim (rep.beta, |rep.label|)) at estimate
  rw [canonical_pair frame bounds rep.beta_mem inside] at estimate
  rcases le_total 0 rep.label with pos | neg
  · simpa only [abs_of_nonneg pos] using estimate
  · rwa [abs_of_nonpos neg, sectionPair_even frame bounds data small rep.beta_mem rep.label_mem] at estimate

end Cartan.PhysicalGraphClosedPairing
