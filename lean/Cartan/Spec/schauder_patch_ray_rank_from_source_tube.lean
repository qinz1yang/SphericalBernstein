import Cartan.Defs
import Cartan.Lib.PatchRayGram

namespace Cartan.Spec

/-- The full rank of the source tube transfers to ray coordinates via a smooth patch lift, whose differential is injective by the patch projection identity. -/
def schauder_patch_ray_rank_from_source_tube : Prop :=
  open scoped Manifold ContDiff in ∀ (k : ℕ) (carrier : Set (Cartan.Vec (k + 6))) (patch : Cartan.PhysicalSchauderAtlas.Patch (k + 4) (k + 6) carrier) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)) (parametrize : Cartan.Sphere (k + 4) → Cartan.Sphere (k + 5)) (lift : Cartan.Vec (k + 4) → Cartan.Sphere (k + 4)), Manifold.IsSmoothEmbedding (𝓡 (k + 4)) (𝓡 (k + 5)) 4 parametrize → ContMDiff (𝓡 (k + 4)) 𝓘(ℝ, Cartan.Vec (k + 6)) 3 (fun foot => normal (parametrize foot).val) → ContMDiffOn (𝓡 (k + 4)) (𝓡 (k + 4)) 4 lift (Cartan.PhysicalSchauderAtlas.ball (k + 4) 3) → Set.EqOn (fun x => (parametrize (lift x)).val) patch.chart (Cartan.PhysicalSchauderAtlas.ball (k + 4) 3) → (∀ pair : Cartan.Sphere (k + 4) × ℝ, pair.2 ∈ Set.Icc (-(1 / 1024 : ℝ)) (1 / 1024) → Function.Injective (mfderiv ((𝓡 (k + 4)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Cartan.Vec (k + 6)) (Cartan.PhysicalSignedTube.rayMap parametrize normal) pair)) → ∀ point ∈ Cartan.PatchRayGram.rayDomain (Cartan.PhysicalSchauderAtlas.ball (k + 4) 3), Function.Injective (fderiv ℝ (Cartan.PatchRayGram.ray patch.chart (normal ∘ patch.chart)) point)

end Cartan.Spec
