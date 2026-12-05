import Cartan.Lib.PhysicalGraphHeight
import Cartan.Lib.PhysicalGraphPlacement
import Cartan.Lib.PhysicalTubeGradientNormal

noncomputable section

open Set Matrix
open scoped Matrix.Norms.Frobenius InnerProductSpace

namespace Cartan.PhysicalFrameOrbitTransport

set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

open PhysicalTubeTransfer PhysicalSignedTube PhysicalGraphSampling PhysicalGraphHeight FoldedGraphPresentation
  FoldedGraphDiagonal PhysicalGraphPlacement PhysicalTubeDefiningFunction PhysicalTubeGradientNormal Round

variable {dim : ℕ} {center : PhysicalCenter} {base : Parametrization dim} {normal : AmbientField dim}

theorem offset_sample (frame : BaseFrame dim center base normal) (rep : Presentation dim)
    {point : Sphere (dim+4)} (present : Presents rep point) (time : ℝ) :
    offset base normal point time = place rep.rotation rep.axis rep.axis_unit
      (normalPoint (physicalFrame center rep.beta rep.label).1 (physicalFrame center rep.beta rep.label).2 time) := by
  have equal := (presents_iff_sample rep point).mp present
  have bp := frame.pointSamples _ rep.beta_mem _ rep.label_mem _ _ rep.axis_unit _ equal
  have bn := frame.normalSamples _ rep.beta_mem _ rep.label_mem _ _ rep.axis_unit _ equal
  dsimp only at bn bp
  simp only [offset, normalPoint, map_add, map_smul]; rw [bn, bp]; rfl

theorem graph_samples (frame : BaseFrame dim center base normal) (bounds : baseBounds dim center) :
    Samples (physicalPoint center) (fun source => (PhysicalTubeGraphEmbedding.graphMap frame.toNormalEmbedding
      (height center) source).val) := by
  intro beta hb label hl rotation axis unit source equal
  let rep : Presentation dim := ⟨beta, hb, label, hl, axis, unit, rotation⟩
  have sample := offset_sample frame rep ((presents_iff_sample rep source).mpr equal) (height center source)
  refine sample.trans ?_
  rw [height_samples bounds hb label rotation axis source equal]
  rfl

theorem rotated (positive : 0 < dim) (frame : BaseFrame dim center base normal) (bounds : baseBounds dim center)
    (rotation : Rotation) (orthogonal : orthogonalGroup (Fin dim) ℝ) :
    Transports base normal (height center) (Polar.actLinearIsometry rotation orthogonal) 1 := by
  intro source
  obtain ⟨rep, present⟩ := exists_presentation positive source
  let otherAxis := WithLp.toLp 2 (orthogonal.val.mulVec rep.axis.ofLp)
  have unit : ‖otherAxis‖ = 1 := (Polar.norm_axial_orthogonal orthogonal rep.axis).trans rep.axis_unit
  let other : Presentation dim := {rep with axis := otherAxis, axis_unit := unit, rotation := rotation * rep.rotation}
  obtain ⟨target, next⟩ := exists_source other
  have ht := height_samples bounds other.beta_mem other.label other.rotation other.axis _ ((presents_iff_sample ..).mp next)
  have hs := height_samples bounds rep.beta_mem rep.label rep.rotation rep.axis _ ((presents_iff_sample ..).mp present)
  refine ⟨target, by rw [ht, hs, one_mul], ?_⟩
  intro time
  rw [one_mul, offset_sample frame rep present, offset_sample frame other next]
  change act rotation orthogonal (act rep.rotation 1 (Folded.meridianPoint rep.axis _)) =
    act (rotation * rep.rotation) 1 (Folded.meridianPoint otherAxis _)
  rw [Polar.act_act, mul_one, FoldedOrbitSymmetries.act_meridian]

theorem uniform_reorder : ∃ rotation : Rotation, ∀ {size : ℕ} (axis : Vec size) (sample : Vec 4),
    reflection size (Folded.meridianPoint axis sample) = act rotation 1 (Folded.meridianPoint axis (FoldedLabelReflection.mirror sample)) := by
  let swap := Equiv.swap (0 : Fin 3) 1
  obtain ⟨rotation, action⟩ := Polar.exists_rotation_permuting_diagonal swap
  refine ⟨rotation, fun {size} axis sample => (coordinates size).injective ?_⟩
  rw [Polar.coordinates_reflection, Polar.coordinates_act]
  simp only [Folded.meridianPoint, LinearIsometryEquiv.apply_symm_apply]
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · change sample 2 • axis = WithLp.toLp 2 ((1 : Matrix _ _ ℝ).mulVec _)
    rw [Matrix.one_mulVec]; rfl
  · apply WithLp.ofLp_injective 2
    apply Prod.ext
    · apply Subtype.ext
      change -(Cartan.frame !₂[sample 0, sample 1, 0, 0, 0]).val =
        rotation.val * (Cartan.frame !₂[(FoldedLabelReflection.mirror sample) 0, (FoldedLabelReflection.mirror sample) 1, 0, 0, 0]).val * rotation.valᵀ
      rw [Polar.section_frame_diagonal sample, Polar.section_frame_diagonal (FoldedLabelReflection.mirror sample), action, Matrix.diagonal_neg]
      congr 1
      funext index
      fin_cases index <;> norm_num [swap, Polar.eigenvalues, FoldedLabelReflection.mirror, Equiv.swap_apply_def] <;> ring
    · rfl

theorem reflected (positive : 0 < dim) (frame : BaseFrame dim center base normal) (bounds : baseBounds dim center) :
    Transports base normal (height center) (reflection dim).toLinearIsometry (-1) := by
  intro source
  obtain ⟨reorder, same⟩ := uniform_reorder
  obtain ⟨rep, present⟩ := exists_presentation positive source
  let other : Presentation dim := ⟨rep.beta, rep.beta_mem, -rep.label,
    ⟨by linarith [rep.label_mem.2], by linarith [rep.label_mem.1]⟩, rep.axis, rep.axis_unit, rep.rotation * reorder⟩
  obtain ⟨target, next⟩ := exists_source other
  have ht := height_samples bounds other.beta_mem other.label other.rotation other.axis _ ((presents_iff_sample ..).mp next)
  have hs := height_samples bounds rep.beta_mem rep.label rep.rotation rep.axis _ ((presents_iff_sample ..).mp present)
  refine ⟨target, ?_, ?_⟩
  · rw [ht, hs, neg_one_mul]; exact angle_neg ..
  · intro time
    rw [neg_one_mul, offset_sample frame rep present, offset_sample frame other next]
    change reflection dim (act rep.rotation 1 (Folded.meridianPoint rep.axis _)) =
      act (rep.rotation * reorder) 1 (Folded.meridianPoint rep.axis (normalPoint
        (physicalFrame center rep.beta (-rep.label)).1 (physicalFrame center rep.beta (-rep.label)).2 (-time)))
    rw [Polar.reflection_act, same, Polar.act_act, one_mul]
    simp only [physicalFrame, FoldedLabelReflection.frame_neg, normalPoint, Real.cos_neg, Real.sin_neg,
      neg_smul, smul_neg, neg_neg, FoldedLabelReflection.mirror_add, FoldedLabelReflection.mirror_smul]

end Cartan.PhysicalFrameOrbitTransport
