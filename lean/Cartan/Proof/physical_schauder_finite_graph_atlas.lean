import Cartan.Spec.physical_schauder_finite_graph_atlas
import Cartan.Lib.RoundEmbeddedSurface
import Cartan.Lib.SchauderAffineReparametrization
import Cartan.Lib.SchauderGraphFiniteCover

noncomputable section

open Set Manifold
open scoped ContDiff Manifold

namespace Cartan.Proof

theorem physical_schauder_finite_graph_atlas : Cartan.Spec.physical_schauder_finite_graph_atlas := by
  intro dim center normal tube
  obtain ⟨parametrize, embedding, rangeEq, _⟩ := tube.parametrization
  let position : Sphere (dim + 4) → Vec (dim + 6) := Subtype.val ∘ parametrize
  have positionEmbedding : Topology.IsEmbedding position :=
    Topology.IsEmbedding.subtypeVal.comp embedding.isEmbedding
  have carrierEq : PhysicalDistanceSchauder.centerSet dim center = range position := by
    change Subtype.val '' PhysicalSignedTube.surface dim center = _
    rw [← rangeEq]
    exact (Set.range_comp Subtype.val parametrize).symm
  rw [carrierEq]
  apply SchauderGraphFiniteCover.atlas_of_centeredGraphs (isCompact_range positionEmbedding.continuous)
  rintro _ ⟨foot, rfl⟩
  let sphereChart := chartAt (Vec (dim + 4)) foot
  have inSource : foot ∈ sphereChart.source := mem_chart_source _ _
  have inTarget := sphereChart.map_source inSource
  have positionRegular : ContMDiff (𝓡 (dim + 4)) 𝓘(ℝ, Vec (dim + 6)) 4 position :=
    (contMDiff_coe_sphere (n := dim + 5)).comp embedding.contMDiff
  have inverseRegular : ContMDiffOn 𝓘(ℝ, Vec (dim + 4)) (𝓡 (dim + 4)) 4
      sphereChart.symm sphereChart.target := contMDiffOn_chart_symm
  let param := position ∘ sphereChart.symm
  have baseEq : param (sphereChart foot) = position foot :=
    congrArg position (sphereChart.left_inv inSource)
  rw [← baseEq]
  apply SchauderAffineReparametrization.centeredGraph_of_parametrization sphereChart.open_target inTarget
  · exact contMDiffOn_iff_contDiffOn.mp (positionRegular.comp_contMDiffOn inverseRegular)
  · apply RoundVar.injective_of_mfderiv_eq
    have inverseDiff := (inverseRegular.contMDiffAt (sphereChart.open_target.mem_nhds inTarget)).mdifferentiableAt
      (by norm_num)
    have positionRank (source : Sphere (dim + 4)) : Function.Injective
        (mfderiv (𝓡 (dim + 4)) 𝓘(ℝ, Vec (dim + 6)) position source) := by
      change Function.Injective (mfderiv _ _ (Subtype.val ∘ parametrize) source)
      rw [mfderiv_comp _ ((contMDiff_coe_sphere (n := dim + 5) (m := 4)).contMDiffAt.mdifferentiableAt
        (by norm_num)) (embedding.contMDiff.contMDiffAt.mdifferentiableAt (by norm_num))]
      exact (mfderiv_coe_sphere_injective _).comp (embedding.isImmersion.mfderiv_injective (by norm_num) _)
    dsimp only [param]
    rw [mfderiv_comp _ (positionRegular.contMDiffAt.mdifferentiableAt (by norm_num)) inverseDiff]
    exact (positionRank _).comp ((mdifferentiable_chart (I := 𝓡 (dim + 4)) foot).symm.mfderiv_injective inTarget)
  · intro piece sub openPiece
    have openPreimage := sphereChart.isOpen_image_symm_of_subset_target openPiece sub
    obtain ⟨region, openRegion, imageEq⟩ := positionEmbedding.isInducing.image_eq_isOpen_inter_range openPreimage
    exact ⟨region, openRegion, (Set.image_comp position sphereChart.symm piece).trans (imageEq.trans (inter_comm _ _))⟩

end Cartan.Proof
