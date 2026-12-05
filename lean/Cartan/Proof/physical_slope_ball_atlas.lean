import Cartan.Spec.physical_slope_ball_atlas
import Cartan.Lib.BoundarylessFullRankImmersion
import Cartan.Lib.EmbeddedSlopeBallCoordinates
import Cartan.Lib.PhysicalSlopeRayTransport

noncomputable section

open Set Metric Manifold Topology Function
open scoped Manifold ContDiff

namespace Cartan.Proof

theorem physical_slope_ball_atlas : Cartan.Spec.physical_slope_ball_atlas := by
  classical
  intro dim center normal tube
  obtain ⟨base, embedding, base_image, _, field_smooth, _, rank⟩ := tube.parametrization
  letI : Fact (Module.finrank ℝ (Vec (dim + 6)) = dim + 5 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let position : Sphere (dim + 4) → Vec (dim + 6) := Subtype.val ∘ base
  have ambient_embedding : IsEmbedding position := IsEmbedding.subtypeVal.comp embedding.isEmbedding
  have smooth : ContMDiff (𝓡 (dim + 4)) (𝓡 (dim + 6)) 4 position :=
    (contMDiff_coe_sphere (n := dim + 5) (E := Vec (dim + 6))).comp embedding.contMDiff
  have image : range position = PhysicalSlopeCharts.Carrier dim center := by
    change range (Subtype.val ∘ base) = Subtype.val '' PhysicalSignedTube.surface dim center
    rw [Set.range_comp, base_image]
  rw [← image]
  refine ⟨isCompact_range smooth.continuous, ?_⟩
  have immersion (foot : Sphere (dim + 4)) : IsImmersionAt (𝓡 (dim + 4)) (𝓡 (dim + 6)) 4 position foot := by
    apply BoundarylessFullRankImmersion.isImmersionAt_of_injective_mfderiv (by decide) smooth
    change Injective (mfderiv _ _ (Subtype.val ∘ base) foot)
    rw [mfderiv_comp (I' := 𝓡 (dim + 5)) _
      ((contMDiff_coe_sphere (n := dim + 5) (E := Vec (dim + 6)) (m := 1)).mdifferentiableAt (by decide))
      (embedding.contMDiff.mdifferentiableAt (by decide))]
    exact (mfderiv_coe_sphere_injective (base foot)).comp (embedding.isImmersion.mfderiv_injective (by decide) foot)
  choose decode contains centered chart param_eq using fun foot =>
    EmbeddedSlopeBallCoordinates.exists_chart smooth ambient_embedding foot (immersion foot)
  let innerPatch := fun foot => decode foot '' ball (0 : Vec (dim + 4)) 1
  have opened (foot) : IsOpen (innerPatch foot) :=
    (decode foot).toOpenPartialHomeomorph.isOpen_image_of_subset_source isOpen_ball
      ((ball_subset_ball (by norm_num : (1 : ℝ) ≤ 4)).trans (contains foot))
  have covers : univ ⊆ ⋃ foot, innerPatch foot := by
    intro foot _
    exact mem_iUnion.mpr ⟨foot, 0, mem_ball_self (by norm_num), centered foot⟩
  obtain ⟨indices, finite_cover⟩ := isCompact_univ.elim_finite_subcover innerPatch opened covers
  let enumerate := indices.equivFin.symm
  refine ⟨indices.card, fun index => chart (enumerate index).val, ?_, ?_⟩
  · intro index
    rw [param_eq]
    exact PhysicalSlopeRayTransport.regular_of_decode smooth field_smooth rank _ (contains _)
  · rintro _ ⟨foot, rfl⟩
    obtain ⟨key, member, site, small, equal⟩ := mem_iUnion₂.mp (finite_cover (mem_univ foot))
    let index : ↥indices := ⟨key, member⟩
    refine ⟨indices.equivFin index, site, small, ?_⟩
    change (chart (indices.equivFin.symm (indices.equivFin index)).val).param site = position foot
    rw [indices.equivFin.symm_apply_apply, param_eq]
    exact congrArg position equal

end Cartan.Proof
