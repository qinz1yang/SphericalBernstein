import Cartan.Spec.round_transverse_small_graph_tube_injective
import Cartan.Lib.TransverseTubeContainment
import Cartan.Lib.TransverseTubeSliceRank
import Cartan.Lib.TransverseSliceInverse
import Cartan.Lib.TransverseSlabTopology

noncomputable section

open Set Filter Topology Manifold
open scoped ContDiff Manifold

namespace Cartan.Proof

open PhysicalTubeTransfer TransverseRayFrame TransverseTubeCoordinates TransverseTubeContainment
  TransverseTubeSliceRank TransverseSliceInverse TransverseSlabTopology

theorem round_transverse_small_graph_tube_injective : Cartan.Spec.round_transverse_small_graph_tube_injective := by
  intro dim base baseNormal param normal baseEmb shape tube emb graph rank
  obtain ⟨coords⟩ := exists_coordinates baseEmb tube
  let ray := sphereRay emb
  let project := coords.foot ∘ ray
  let height := coords.height ∘ ray
  let model := (𝓡 (dim+4)).prod 𝓘(ℝ,ℝ)
  have smooth : ContMDiff model (𝓡 (dim+5)) 1 ray := sphereRaySmooth emb (by decide) (by decide)
  have inside (pair) (hp : pair ∈ slab dim) : ray pair ∈ region base baseNormal radius :=
    (inside_slab coords emb graph pair.1 (abs_le.mpr hp.2)).1
  have injective : InjOn (fun pair => (project pair, height pair)) (slab dim) := by
    apply slab_injective
    · intro pair hp
      exact ((coords.smoothFoot _ (inside pair hp)).continuousAt.comp (smooth pair).continuousAt).continuousWithinAt
    · intro pair hp
      exact ((coords.smoothHeight _ (inside pair hp)).continuousAt.comp (smooth pair).continuousAt).continuousWithinAt
    · intro time ht
      apply sphere_slice_bijective (by omega)
      apply slice_local_homeomorph
      · intro x
        have lift : ContMDiffAt (𝓡 (dim+4)) model 1 (fun z : Sphere (dim+4) => (z,time)) x :=
          contMDiffAt_id.prodMk contMDiffAt_const
        exact ((coords.smoothFoot _ (inside (x,time) ⟨trivial,ht⟩)).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).comp
          (f := fun z => ray (z,time)) x ((smooth (x,time)).comp x lift)
      · intro x
        exact slice_rank coords emb rank x ⟨trivial,ht⟩ (inside (x,time) ⟨trivial,ht⟩)
          (positive_pairing coords emb graph shape x (abs_le.mpr ht))
    · intro pair hp
      have hs : pair ∈ slab dim := ⟨trivial,Ioo_subset_Icc_self hp⟩
      change map ((fun q => (coords.foot q,coords.height q)) ∘ ray) (𝓝 pair) = _
      rw [← map_map,show map ray (𝓝 pair) = 𝓝 (ray pair) from ray_open_at emb rank hs]
      exact coordinate_nhds coords (inside pair hs)
  intro first hf second hs eqn
  apply injective hf hs
  exact congrArg (fun q => (coords.foot q,coords.height q)) (show ray first = ray second from Subtype.ext eqn)

end Cartan.Proof
