import Cartan.Defs
import Cartan.Lib.PhysicalSchauderAtlas

namespace Cartan.Spec

/-- A full-dimensional projected patch in the image of a C4 sphere embedding lifts C4 to the source sphere on the ball of radius three. -/
def schauder_center_patch_source_lift : Prop :=
  open scoped Manifold ContDiff in ∀ (k : ℕ) (carrier : Set (Cartan.Sphere (k + 5))) (parametrize : Cartan.Sphere (k + 4) → Cartan.Sphere (k + 5)), Manifold.IsSmoothEmbedding (𝓡 (k + 4)) (𝓡 (k + 5)) 4 parametrize → Set.range parametrize = carrier → ∀ patch : Cartan.PhysicalSchauderAtlas.Patch (k + 4) (k + 6) (Cartan.Round.inSpace carrier), ∃ lift : Cartan.Vec (k + 4) → Cartan.Sphere (k + 4), ContMDiffOn (𝓡 (k + 4)) (𝓡 (k + 4)) 4 lift (Cartan.PhysicalSchauderAtlas.ball (k + 4) 3) ∧ Set.EqOn (fun x => (parametrize (lift x)).val) patch.chart (Cartan.PhysicalSchauderAtlas.ball (k + 4) 3)

end Cartan.Spec
