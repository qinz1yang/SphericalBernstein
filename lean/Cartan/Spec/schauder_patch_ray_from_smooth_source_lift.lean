import Cartan.Defs
import Cartan.Lib.PatchRayGram

namespace Cartan.Spec

/-- A C3 normal trace on the source and a smooth lift give joint C3 normal-ray coordinates on the height strip. -/
def schauder_patch_ray_from_smooth_source_lift : Prop :=
  open scoped Manifold ContDiff in ∀ (k : ℕ) (domain : Set (Cartan.Vec (k + 4))) (chart : Cartan.Vec (k + 4) → Cartan.Vec (k + 6)) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)) (parametrize : Cartan.Sphere (k + 4) → Cartan.Sphere (k + 5)) (lift : Cartan.Vec (k + 4) → Cartan.Sphere (k + 4)), ContDiffOn ℝ 3 chart domain → ContMDiff (𝓡 (k + 4)) 𝓘(ℝ, Cartan.Vec (k + 6)) 3 (fun foot => normal (parametrize foot).val) → ContMDiffOn (𝓡 (k + 4)) (𝓡 (k + 4)) 4 lift domain → Set.EqOn (fun x => (parametrize (lift x)).val) chart domain → ContDiffOn ℝ 3 (Cartan.PatchRayGram.ray chart (normal ∘ chart)) (Cartan.PatchRayGram.rayDomain domain)

end Cartan.Spec
