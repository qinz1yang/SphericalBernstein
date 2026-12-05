import Cartan.Lib.RoundEmbeddedSurface
import Cartan.Lib.EuclidVarSubmanifold

noncomputable section

open Set Manifold
open scoped ContDiff Manifold
open Cartan.EuclidVar.Analysis.GeometricMeasure.Submanifold

namespace Cartan.CompactSphereImmersionCharts

theorem range_submanifold {dim ambient : ℕ} {plot : Sphere dim → Vec ambient}
    (regular : ContMDiff (𝓡 dim) 𝓘(ℝ, Vec ambient) 2 plot)
    (injective : Function.Injective plot)
    (rank : ∀ point, Function.Injective (mfderiv (𝓡 dim) 𝓘(ℝ, Vec ambient) plot point)) :
    IsEuclideanSubmanifold (E := Vec dim) 2 (range plot) := by
  have embedding := (regular.continuous.isClosedEmbedding injective).isEmbedding
  refine ⟨by decide, ?_⟩
  rintro _ ⟨foot, rfl⟩
  let chart := chartAt (Vec dim) foot
  obtain ⟨region, openRegion, preimageEq⟩ := embedding.isInducing.isOpen_iff.mp chart.open_source
  have footMem : foot ∈ chart.source := mem_chart_source _ _
  have memRegion : plot foot ∈ region := show foot ∈ plot ⁻¹' region from preimageEq.symm ▸ footMem
  have inverseRegular : ContMDiffOn 𝓘(ℝ, Vec dim) (𝓡 dim) 2 chart.symm chart.target :=
    contMDiffOn_chart_symm
  refine ⟨chart.target, region, plot ∘ chart.symm, memRegion, chart.open_target, openRegion,
    contMDiffOn_iff_contDiffOn.mp (regular.comp_contMDiffOn inverseRegular), ?_, ?_, ?_, ?_⟩
  · intro first firstMem second secondMem equal
    exact chart.symm.injOn firstMem secondMem (injective equal)
  · rw [image_comp, chart.symm_image_target_eq_source, ← preimageEq, image_preimage_eq_inter_range]
  · intro compactSet compact inside
    have inSource : plot ⁻¹' compactSet ⊆ chart.source := preimageEq ▸ preimage_mono inside
    change IsCompact (chart.target ∩ chart.symm ⁻¹' (plot ⁻¹' compactSet))
    rw [← chart.image_eq_target_inter_inv_preimage inSource]
    exact (compact.isClosed.preimage regular.continuous).isCompact.image_of_continuousOn
      (chart.continuousOn.mono inSource)
  · intro coord member
    apply RoundVar.injective_of_mfderiv_eq
    have inverseDiff := (inverseRegular.contMDiffAt (chart.open_target.mem_nhds member)).mdifferentiableAt
      (by decide)
    rw [mfderiv_comp coord (regular.mdifferentiableAt (by decide)) inverseDiff]
    exact (rank _).comp ((mdifferentiable_chart (I := 𝓡 dim) foot).symm.mfderiv_injective member)

end Cartan.CompactSphereImmersionCharts
