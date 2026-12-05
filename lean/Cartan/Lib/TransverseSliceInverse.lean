import Cartan.Defs
import Cartan.Lib.BoundarylessNeighborhoodInverse

noncomputable section

open Set Filter Topology Manifold Function
open scoped ContDiff Manifold

namespace Cartan.TransverseSliceInverse

theorem slice_local_homeomorph {dim : ℕ} {f : Sphere dim → Sphere dim}
    (smooth : ContMDiff (𝓡 dim) (𝓡 dim) 1 f) (rank : ∀ x, Injective (mfderiv (𝓡 dim) (𝓡 dim) f x)) :
    IsLocalHomeomorph f := by
  have opened : IsOpenMap f := isOpenMap_iff_nhds_le.mpr fun x =>
    (BoundarylessNeighborhoodInverse.map_nhds_of_full_rank (smooth x) (rank x) rfl).ge
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro x
  let fromChart := chartAt (Vec dim) x
  let toChart := chartAt (Vec dim) (f x)
  let written := toChart ∘ f ∘ fromChart.symm
  let linear : Vec dim →L[ℝ] Vec dim := mfderiv (𝓡 dim) (𝓡 dim) f x
  have bij : Bijective linear := ⟨rank x,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl (f := linear.toLinearMap)).mp (rank x)⟩
  let equiv := (LinearEquiv.ofBijective linear.toLinearMap bij).toContinuousLinearEquiv
  have reg : ContDiffAt ℝ 1 written (fromChart x) := by
    simpa only [written,fromChart,toChart,ModelWithCorners.range_eq_univ, contDiffWithinAt_univ] using! (contMDiffAt_iff.mp (smooth x)).2
  have diff : HasFDerivAt written (equiv : Vec dim →L[ℝ] Vec dim) (fromChart x) :=
    ((smooth x).mdifferentiableAt (by decide)).hasMFDerivAt.2.hasFDerivAt (by rw [ModelWithCorners.range_eq_univ]; exact univ_mem)
  let inverseChart := reg.toOpenPartialHomeomorph written diff (by decide)
  let domain := fromChart.source ∩ fromChart ⁻¹' inverseChart.source
  have domOpen : IsOpen domain := fromChart.isOpen_inter_preimage inverseChart.open_source
  refine ⟨domain,domOpen.mem_nhds ⟨mem_chart_source _ _,reg.mem_toOpenPartialHomeomorph_source diff (by decide)⟩, ?_⟩
  apply isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
  refine ⟨smooth.continuous.comp continuous_subtype_val, ?_, opened.comp domOpen.isOpenEmbedding_subtypeVal.isOpenMap⟩
  intro first second same
  apply Subtype.ext
  apply fromChart.injOn first.property.1 second.property.1
  apply inverseChart.injOn first.property.2 second.property.2
  change toChart (f (fromChart.symm (fromChart first.val))) = toChart (f (fromChart.symm (fromChart second.val)))
  rw [fromChart.left_inv first.property.1,fromChart.left_inv second.property.1]
  exact congrArg toChart same

end Cartan.TransverseSliceInverse
