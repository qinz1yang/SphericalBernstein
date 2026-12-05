import Cartan.Lib.PhysicalTubeTransfer
import Cartan.Lib.BoundarylessFullRankImmersion
import Cartan.Lib.NormalTubeLocal

noncomputable section

open Manifold Set Metric
open scoped ContDiff Manifold InnerProductSpace Topology

namespace Cartan.PhysicalTubeGraphEmbedding

open PhysicalTubeTransfer Round

theorem height_lt_radius : (17 / 1000 : ℝ) < Real.arctan (1 / 49) := by
  apply lt_of_lt_of_le _ (Real.sin_le (Real.arctan_nonneg.mpr (by norm_num)))
  rw [Real.sin_arctan]
  apply (lt_div_iff₀ (by positivity)).mpr
  have root := Real.sq_sqrt (show 0 ≤ 1 + (1/49 : ℝ)^2 by norm_num)
  nlinarith only [root]

variable {dim : ℕ} {base : Parametrization dim} {normal : AmbientField dim}

private theorem base_member (point : Sphere (dim+4)) : (base point).val ∈ inSpace (range base) :=
  ⟨base point, mem_range_self point, rfl⟩

def graphMap (frame : NormalEmbedding ∞ ∞ base normal) (height : Sphere (dim+4) → ℝ) : Parametrization dim :=
  fun point => ⟨normalPoint (base point).val (normal (base point).val) (height point),
    mem_sphere_zero_iff_norm.mpr (NormalTube.norm_normalPoint (mem_sphere_zero_iff_norm.mp (base point).property)
      (frame.unit _ (base_member point)).1 (frame.unit _ (base_member point)).2 _)⟩

theorem graphMap_smooth (frame : NormalEmbedding ∞ ∞ base normal) {height : Sphere (dim+4) → ℝ}
    (smooth : ContMDiff (𝓡 (dim+4)) 𝓘(ℝ, ℝ) 4 height) : ContMDiff (𝓡 (dim+4)) (𝓡 (dim+5)) 4 (graphMap frame height) := by
  letI : Fact (Module.finrank ℝ (Vec (dim+6)) = dim+5+1) := ⟨finrank_euclideanSpace_fin⟩
  have baseSmooth := (contMDiff_coe_sphere (n := dim+5) (E := Vec (dim+6)) (m := 4)).comp
    (frame.embedded.contMDiff.of_le (by norm_num))
  have ns : ContMDiff (𝓡 (dim+4)) 𝓘(ℝ, Vec (dim+6)) 4 (fun point => normal (base point).val) :=
    frame.smoothNormal.of_le (by norm_num)
  exact (((Real.contDiff_cos.contMDiff.comp smooth).smul baseSmooth).add
    ((Real.contDiff_sin.contMDiff.comp smooth).smul ns)).codRestrict_sphere _

set_option maxHeartbeats 1200000 in
theorem graphMap_embedding (frame : NormalEmbedding ∞ ∞ base normal) {radius : ℝ}
    (tube : TubeCoordinates (range base) normal radius) {height : Sphere (dim+4) → ℝ}
    (smooth : ContMDiff (𝓡 (dim+4)) 𝓘(ℝ, ℝ) 4 height) (small : ∀ point, |height point| < radius) :
    IsSmoothEmbedding (𝓡 (dim+4)) (𝓡 (dim+5)) 4 (graphMap frame height) := by
  letI : Fact (Module.finrank ℝ (Vec (dim+6)) = dim+5+1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨regionOpen, foot, _, footSmooth, _, coords⟩ := tube
  let graph := graphMap frame height
  have member (point : Sphere (dim+4)) : graph point ∈ tubeRegion (range base) normal radius :=
    ⟨_, base_member point, _, small point, rfl⟩
  have readFoot (point : Sphere (dim+4)) : foot (graph point) = (base point).val :=
    (coords _ (base_member point) _ (small point) _ rfl).1
  have gs := graphMap_smooth frame smooth
  have inj : Function.Injective graph := by
    intro left right equal
    apply frame.embedded.isEmbedding.injective
    exact Subtype.ext ((readFoot left).symm.trans ((congrArg foot equal).trans (readFoot right)))
  refine ⟨BoundarylessFullRankImmersion.isImmersion_of_injective_mfderiv (by decide) gs ?_,
    (gs.continuous.isClosedEmbedding inj).isEmbedding⟩
  intro point
  have fs := (footSmooth.contMDiffAt (regionOpen.mem_nhds (member point))).mdifferentiableAt (by simp)
  have throughGraph := mfderiv_comp (I := 𝓡 (dim+4)) (I' := 𝓡 (dim+5)) (I'' := 𝓘(ℝ, Vec (dim+6))) point fs
    (gs.mdifferentiableAt (by decide))
  have throughBase := mfderiv_comp (I := 𝓡 (dim+4)) (I' := 𝓡 (dim+5)) (I'' := 𝓘(ℝ, Vec (dim+6))) point
    ((contMDiff_coe_sphere (n := dim+5) (E := Vec (dim+6)) (m := 1)).mdifferentiableAt (by decide))
    (frame.embedded.contMDiff.mdifferentiableAt (by simp))
  have same : foot ∘ graph = Subtype.val ∘ base := funext readFoot
  change mfderiv _ _ (foot ∘ graph) point = _ at throughGraph
  rw [same, throughBase] at throughGraph
  have ambientInj := (mfderiv_coe_sphere_injective (base point)).comp
    (frame.embedded.isImmersion.mfderiv_injective (by simp) point)
  intro first second equal
  apply ambientInj
  exact (DFunLike.congr_fun throughGraph first).trans
    ((congrArg (mfderiv (𝓡 (dim+5)) 𝓘(ℝ, Vec (dim+6)) foot (graph point)) equal).trans
      (DFunLike.congr_fun throughGraph second).symm)

end Cartan.PhysicalTubeGraphEmbedding
