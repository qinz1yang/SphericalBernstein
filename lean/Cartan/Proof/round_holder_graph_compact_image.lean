import Cartan.Spec.round_holder_graph_compact_image
import Cartan.Lib.RoundNormalSetup
import Cartan.Lib.RoundPatchFieldExtension

open Set Topology

namespace Cartan.Proof

open PhysicalHolderJetBounds

set_option maxHeartbeats 2400000 in
theorem round_holder_graph_compact_image : Cartan.Spec.round_holder_graph_compact_image := by
  intro dim surface normal closed unit order
  let base : surface → Vec (dim + 6) := fun foot => foot.val.val
  have baseCont : Continuous base := continuous_subtype_val.comp continuous_subtype_val
  have baseMem (foot : surface) : base foot ∈ Round.inSpace (surface : Set _) :=
    ⟨foot.val, foot.property, rfl⟩
  have normalOn : ContinuousOn normal (Round.inSpace (surface : Set _)) := by
    intro point member
    obtain ⟨patch, valid⟩ := closed.2.2 point member
    obtain ⟨extension, smooth, agree⟩ :=
      PatchFieldExtension.exists_smooth_extension valid (unit.1 point patch valid)
    exact smooth.continuousAt.continuousWithinAt.congr_of_eventuallyEq_of_mem agree.symm member
  have normalCont : Continuous (fun foot : surface => normal (base foot)) :=
    normalOn.comp_continuous baseCont baseMem
  have evalCont : Continuous (fun pair : Ambient dim order × Vec (dim + 6) =>
      valueMap pair.1 pair.2) := by
    apply continuous_prod_of_continuous_lipschitzWith _ 1
    · intro height
      exact (contDiffOn_univ.mp (jetBound_norm height).regular).continuous
    · intro point
      apply lipschitzWith_iff_dist_le_mul.mpr
      intro left right
      simp only [NNReal.coe_one, one_mul, dist_eq_norm]
      exact PhysicalHolderAmbient.norm_contDiffHolderSpace_apply_le (left - right) point
  let graphPoint (height : Ambient dim order) (foot : surface) : Sphere (dim + 5) :=
    ⟨Round.normalPoint (base foot) (normal (base foot)) (valueMap height (base foot)), by
      obtain ⟨unitLength, perpendicular⟩ := RoundVar.unitNormal_at closed.2.2 unit (baseMem foot)
      exact mem_sphere_zero_iff_norm.mpr (RoundVar.norm_normalPoint
        (norm_eq_of_mem_sphere foot.val) unitLength perpendicular _)⟩
  have joint : Continuous (Function.uncurry graphPoint) := by
    have footCont : Continuous (fun pair : Ambient dim order × surface => base pair.2) :=
      baseCont.comp continuous_snd
    have heightCont := evalCont.comp (continuous_fst.prodMk footCont)
    apply Continuous.subtype_mk
    exact ((Real.continuous_cos.comp heightCont).smul footCont).add
      ((Real.continuous_sin.comp heightCont).smul (normalCont.comp continuous_snd))
  let image : Ambient dim order → FoldedGateImages.Surface dim := fun height =>
    (⊤ : TopologicalSpace.Compacts surface).map (graphPoint height)
      (joint.comp (f := fun foot : surface => (height, foot))
        (continuous_const.prodMk continuous_id))
  have carrier (height : Ambient dim order) : (image height : Set _) =
      Round.graph (surface : Set _) normal (valueMap height) := by
    change graphPoint height '' (univ : Set surface) = _
    ext point
    constructor
    · rintro ⟨foot, _, rfl⟩
      exact ⟨base foot, baseMem foot, rfl⟩
    · rintro ⟨_, ⟨foot, member, rfl⟩, eq⟩
      exact ⟨⟨foot, member⟩, mem_univ _, Subtype.ext eq⟩
  refine ⟨image, ?_, ?_, carrier⟩
  · apply TopologicalSpace.Compacts.ext
    rw [carrier, map_zero]
    ext point
    simp [Round.graph, Round.normalPoint, Round.inSpace]
  · exact Continuous.compacts_map' (f := fun _ : Ambient dim order =>
      (⊤ : TopologicalSpace.Compacts surface)) (g := graphPoint) continuous_const joint

end Cartan.Proof
