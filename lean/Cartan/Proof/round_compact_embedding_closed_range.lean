import Cartan.Spec.round_compact_embedding_closed_range

open Set Manifold Topology Cartan.Round
open scoped Manifold ContDiff

namespace Cartan.Proof

theorem round_compact_embedding_closed_range : Cartan.Spec.round_compact_embedding_closed_range := by
  intro dim source _ _ _ _ _ _ embedding hemb
  letI : Fact (Module.finrank ℝ (Space (dim + 2)) = dim + 1 + 1) := ⟨by simp [Space]⟩
  let ambient : source → Space (dim + 2) := Subtype.val ∘ embedding
  have hsphere : ContMDiff (𝓡 (dim + 1)) 𝓘(ℝ, Space (dim + 2)) ∞
      (Subtype.val : Cartan.Sphere (dim + 1) → Space (dim + 2)) := contMDiff_coe_sphere
  have hsmooth : ContMDiff 𝓘(ℝ, Space dim) 𝓘(ℝ, Space (dim + 2)) ∞ ambient :=
    hsphere.comp hemb.contMDiff
  have htop : IsEmbedding ambient := IsEmbedding.subtypeVal.comp hemb.isEmbedding
  have hinj (point : source) : Function.Injective (mvfderiv 𝓘(ℝ, Space dim) ambient point) := by
    dsimp only [ambient]
    rw [mvfderiv_comp point (hsphere.mdifferentiableAt (by simp))
      (hemb.contMDiff.mdifferentiableAt (by simp))]
    exact (injective_mvfderiv_subtypeVal_sphere (n := dim + 1) (embedding point)).comp
      (hemb.isImmersion.mfderiv_injective (by simp) point)
  refine ⟨Set.range_nonempty embedding, isCompact_range hemb.isEmbedding.continuous, ?_⟩
  rintro _ ⟨_, ⟨point, rfl⟩, rfl⟩
  let coord := chartAt (Space dim) point
  have hpoint : point ∈ coord.source := mem_chart_source _ _
  refine ⟨⟨ambient ∘ coord.symm, coord point⟩, ?_, coord.target, coord.map_source hpoint,
    coord.open_target, ?_, ?_, ?_, ?_⟩
  · change ambient (coord.symm (coord point)) = ambient point
    rw [coord.left_inv hpoint]
  · exact contMDiffOn_iff_contDiffOn.mp (hsmooth.comp_contMDiffOn
      (contMDiffOn_chart_symm (I := 𝓘(ℝ, Space dim)) (x := point)))
  · intro base hbase
    have hcoord : coord.MDifferentiable 𝓘(ℝ, Space dim) 𝓘(ℝ, Space dim) :=
      mdifferentiable_chart point
    have hcomp : Function.Injective (mvfderiv 𝓘(ℝ, Space dim) (ambient ∘ coord.symm) base) := by
      rw [mvfderiv_comp base (hsmooth.mdifferentiableAt (by simp))
        (hcoord.mdifferentiableAt_symm hbase)]
      exact (hinj (coord.symm base)).comp (hcoord.symm.mfderiv_injective hbase)
    rw [mvfderiv_eq_fderiv] at hcomp
    exact hcomp
  · exact htop.comp coord.symm.isOpenEmbedding_restrict.isEmbedding
  · obtain ⟨neighborhood, hopen, heq⟩ := htop.isInducing.image_eq_isOpen_inter_range coord.open_source
    refine ⟨neighborhood, hopen, ?_⟩
    change (ambient ∘ coord.symm) '' coord.target = inSpace (range embedding) ∩ neighborhood
    rw [image_comp, coord.symm_image_target_eq_source, heq, inter_comm]
    exact congrArg (· ∩ neighborhood) (Set.range_comp Subtype.val embedding)

end Cartan.Proof
