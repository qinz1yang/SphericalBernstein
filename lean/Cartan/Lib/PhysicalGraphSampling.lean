import Cartan.Lib.PhysicalTubeTransfer
import Cartan.Lib.FoldedGraphPresentation
import Cartan.Lib.FoldedReflectionBinding

noncomputable section

open Set
open scoped Matrix.Norms.Frobenius InnerProductSpace

namespace Cartan.PhysicalGraphSampling

open PhysicalTubeTransfer PhysicalSignedTube FoldedGraphPresentation FoldedGraphDiagonal

theorem presents_iff_sample {dim : ℕ} (rep : Presentation dim) (point : Sphere (dim + 4)) :
    Presents rep point ↔ point.val = sourceSample rep.rotation rep.axis rep.beta rep.label := by
  unfold Presents FoldedOrbitLift.matrixPart sourceSample
  dsimp only
  rw [source_matrix]
  constructor
  · rintro ⟨front, back⟩
    apply (split dim 5).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    apply WithLp.ofLp_injective 2
    exact Prod.ext front (frame.injective (back.trans (frame.apply_symm_apply _).symm))
  · intro equal
    rw [equal, LinearIsometryEquiv.apply_symm_apply]
    exact ⟨rfl, frame.apply_symm_apply _⟩

set_option maxHeartbeats 1800000 in
theorem image_of_samples {dim : ℕ} (positive : 0 < dim) {sectionMap : Field (Vec 4)}
    {parametrize : Parametrization dim}
    (samples : Samples sectionMap (fun point => (parametrize point).val)) :
    range parametrize = Folded.orbitImage dim sectionMap := by
  ext target
  constructor
  · rintro ⟨point, rfl⟩
    obtain ⟨rep, member⟩ := exists_presentation positive point
    exact ⟨rep.beta, rep.beta_mem, rep.label, rep.label_mem, rep.axis, rep.axis_unit, rep.rotation,
      samples _ rep.beta_mem _ rep.label_mem _ _ rep.axis_unit point ((presents_iff_sample ..).mp member)⟩
  · rintro ⟨beta, bound, label, ordered, axis, unit, rotation, targetEq⟩
    let rep : Presentation dim := ⟨beta, bound, label, ordered, axis, unit, rotation⟩
    obtain ⟨point, member⟩ := exists_source rep
    exact ⟨point, Subtype.ext ((samples beta bound label ordered rotation axis unit point
      ((presents_iff_sample rep point).mp member)).trans targetEq.symm)⟩

theorem angle_neg (center : PhysicalCenter) (beta label : ℝ) :
    physicalAngle center beta (-label) = -physicalAngle center beta label := by
  unfold physicalAngle
  simp only [mul_neg, Real.sin_neg, neg_sq, FoldedLabelReflection.seed_neg, neg_mul, neg_add_rev]
  ring

theorem point_neg (center : PhysicalCenter) (beta label : ℝ) :
    physicalPoint center beta (-label) = FoldedLabelReflection.mirror (physicalPoint center beta label) := by
  simp only [physicalPoint, physicalFrame, FoldedLabelReflection.frame_neg, angle_neg,
    Real.cos_neg, Real.sin_neg, neg_smul, smul_neg, neg_neg,
    FoldedLabelReflection.mirror_add, FoldedLabelReflection.mirror_smul]

theorem reflected_image (dim : ℕ) (center : PhysicalCenter) : sigma '' surface dim center = surface dim center := by
  have maps : MapsTo sigma (surface dim center) (surface dim center) := by
    rintro point ⟨beta, hb, label, hl, axis, ha, rotation, hp⟩
    obtain ⟨reorder, equal⟩ := FoldedReflectionBinding.reflected_meridian axis (physicalPoint center beta label)
    refine ⟨beta, hb, -label, ⟨by linarith [hl.2], by linarith [hl.1]⟩, axis, ha, rotation * reorder, ?_⟩
    change reflection dim point.val = _
    rw [hp, Polar.reflection_act, equal, Polar.act_act, one_mul, point_neg]
  exact maps.image_subset.antisymm (fun point member => ⟨sigma point, maps member, Polar.sigma_involutive dim point⟩)

theorem angle_bound_interior {dim : ℕ} {center : PhysicalCenter} (checked : physicalBounds dim center)
    {beta label : ℝ} (member : interior beta label) : |physicalAngle center beta label| ≤ 17 / 1000 := by
  have squared := (checked _ _ member).1
  apply abs_le.mpr
  split at squared <;> constructor <;> nlinarith only [squared]

theorem normal_pairing_interior {dim : ℕ} {center : PhysicalCenter} (checked : physicalBounds dim center)
    {beta label : ℝ} (member : interior beta label) :
    3 / 4 < inner ℝ (compactNormal (physicalPoint center) beta label)
      (Round.normalDirection (physicalFrame center beta label).1 (physicalFrame center beta label).2
        (physicalAngle center beta label)) := by
  have pairing := (checked _ _ member).2.1
  rw [Round.normalDirection, neg_smul, add_comm, ← sub_eq_add_neg]
  apply lt_of_lt_of_le _ pairing
  split <;> norm_num

end Cartan.PhysicalGraphSampling
