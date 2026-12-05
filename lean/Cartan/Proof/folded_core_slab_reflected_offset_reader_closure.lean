import Cartan.Spec.folded_core_slab_reflected_offset_reader_closure
import Cartan.Lib.SlabRaySeam
import Cartan.Lib.CylinderSignedAntipodalBounds

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Cartan.Proof

open AngularCylinder FoldedCoreSlab FoldedSlabDistanceFrame SharpContinuation
open CylinderAntipodalTrace CylinderSignedAntipodalBounds

set_option maxHeartbeats 3200000 in
theorem folded_core_slab_reflected_offset_reader_closure :
    Cartan.Spec.folded_core_slab_reflected_offset_reader_closure := by
  intro moving rows param speed curvature sectionMap meridian positive height heightBound graph model point inside
  obtain ⟨logq, radial, label, valid, rot, rfl⟩ := model.covers point inside
  let offset := height logq label
  let curve := fun angle => ray param sectionMap logq angle offset rot
  have bounded : |offset| ≤ 1 / 2 ^ 23 := heightBound logq label valid
  have small : |offset| < 1 / 2 ^ 22 := bounded.trans_lt (by norm_num)
  have band : Real.exp logq ∈ Ioo (1 / 4 : ℝ) 13 :=
    ⟨lt_of_lt_of_le (by norm_num) radial.1, lt_of_le_of_lt radial.2 (by norm_num)⟩
  let wall := Real.pi / 6
  have wallPos : 0 < wall := by dsimp [wall]; positivity
  have positiveLabel {angle : ℝ} (member : angle ∈ Ioo 0 wall) : angle ∈ labels :=
    ⟨(neg_nonpos.mpr wallPos.le).trans member.1.le, member.2.le⟩
  have negativeLabel {angle : ℝ} (member : angle ∈ Ioo 0 wall) : -angle ∈ labels :=
    ⟨neg_le_neg member.2.le, (neg_nonpos.mpr member.1.le).trans wallPos.le⟩
  obtain ⟨swap, reorder⟩ := SlabRaySeam.signed_ray_reorder moving rows param
  have reflectRay (time angle amplitude : ℝ) (rotation : FoldedBindingDisk.Rotation) :
      antipode (ray param sectionMap time angle amplitude rotation) =
        ray param sectionMap time (-angle) (-amplitude) (rotation * swap) := by
    simp only [sectionMap, antipode_apply]
    have clock (sectionField : Field (Vec 4)) (scale time arg amplitude : ℝ)
        (rotation : FoldedBindingDisk.Rotation) :
        (ray scale sectionField time arg amplitude rotation).1 = timeAt scale time := rfl
    simp only [clock]
    exact (reorder time angle amplitude rotation).symm
  have smooth (pos : Point 6) (member : pos ∈ graph.tube) : ContDiffAt ℝ ∞ graph.distance pos :=
    graph.smooth_distance.contDiffAt (graph.tube_open.mem_nhds member)
  have reads : ReadsPositive param sectionMap graph.distance := by
    intro time allowed angle pos amplitude close rotation
    obtain ⟨member, _, value, _⟩ := model.rays time allowed angle (positiveLabel pos) amplitude close rotation
    exact ⟨(smooth _ member).of_le (by simp), value⟩
  have readsMirror : ReadsPositive param sectionMap (signedPullback graph.distance) := by
    intro time allowed angle pos amplitude close rotation
    obtain ⟨member, _, value, _⟩ := model.rays time allowed (-angle) (negativeLabel pos) (-amplitude)
      (by simpa only [abs_neg] using close) (rotation * swap)
    rw [← reflectRay] at member value
    refine ⟨(((smooth _ member).of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)).comp _ antipode.contDiff.contDiffAt).neg, ?_⟩
    simp only [signedPullback, value, neg_neg]
  let interior := Ioo (-wall) 0 ∪ Ioo 0 wall
  have subset : interior ⊆ labels := by
    rintro angle (neg | pos)
    · exact ⟨neg.1.le, neg.2.le.trans wallPos.le⟩
    · exact positiveLabel pos
  have limit : label ∈ closure interior := by
    change label ∈ closure (Ioo (-wall) 0 ∪ Ioo 0 wall)
    rw [closure_union, closure_Ioo (neg_lt_zero.mpr wallPos).ne, closure_Ioo wallPos.ne]
    rcases le_total label 0 with neg | pos
    · exact Or.inl ⟨valid.1, neg⟩
    · exact Or.inr ⟨pos, valid.2⟩
  have interiorBounds (angle : ℝ) (member : angle ∈ interior) :
      length (grad graph.distance (curve angle)) ≤ speed ∧ hessianBound graph.distance (curve angle) curvature := by
    rcases member with neg | pos
    · have opposite : -angle ∈ Ioo 0 wall := ⟨neg_pos.mpr neg.2, by linarith [neg.1]⟩
      let rotation := rot * swap⁻¹
      let foot := ray param sectionMap logq (-angle) (-offset) rotation
      have image : antipode foot = curve angle := by
        simpa only [foot, rotation, curve, neg_neg, mul_assoc, inv_mul_cancel, mul_one] using
          reflectRay logq (-angle) (-offset) rotation
      have inTube := (model.rays logq band angle (subset (Or.inl neg)) offset small rot).1
      have regular : ContDiffAt ℝ ∞ graph.distance (antipode foot) := image.symm ▸ smooth (curve angle) inTube
      rw [← image]
      exact bounds_at_antipode regular (positive _ readsMirror logq radial (-angle) opposite (-offset)
        (by simpa only [abs_neg] using bounded) rotation)
    · exact positive _ reads logq radial angle pos offset bounded rot
  have curveCont : ContinuousWithinAt curve interior label := by
    have same : curve = fun angle => CoreSlabOrbitCoordinates.sample (Folded.sectionSlice sectionMap)
        param rot false logq angle offset := by
      funext angle
      simpa only [curve, sectionMap, CoreSlabOrbitCoordinates.sign, Bool.false_eq_true, ite_false, one_mul]
        using (CoreSlabOrbitCoordinates.sample_eq moving rows param rot false logq angle offset).symm
    rw [same]
    have coords := (meridian logq radial offset label valid).mono subset
    have lifted := (CoreSlabOrbitCoordinates.lift rot false).continuous.continuousAt.comp_continuousWithinAt coords
    exact (continuousWithinAt_const (b := timeAt param logq)).prodMk lifted
  have atRay := smooth (curve label) (model.rays logq band label valid offset small rot).1
  have gradReg := gradSmoothAt atRay
  have normCont : ContinuousAt (fun pos => length (grad graph.distance pos)) (curve label) :=
    Real.continuous_sqrt.continuousAt.comp (Bochner.smoothPair gradReg gradReg).continuousAt
  constructor
  · exact ContinuousWithinAt.closure_le limit (normCont.comp_continuousWithinAt curveCont)
      continuousWithinAt_const (fun angle member => (interiorBounds angle member).1)
  · intro left right
    have hessCont := (Bochner.smoothHessian atRay (contDiffAt_const (c := left))
      (contDiffAt_const (c := right))).continuousAt.abs
    exact ContinuousWithinAt.closure_le limit (hessCont.comp_continuousWithinAt curveCont)
      continuousWithinAt_const (fun angle member => (interiorBounds angle member).2 left right)

end Cartan.Proof
