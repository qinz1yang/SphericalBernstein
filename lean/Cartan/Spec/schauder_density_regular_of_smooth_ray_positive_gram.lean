import Cartan.Defs
import Cartan.Lib.PatchRayGram

namespace Cartan.Spec

/-- The positive Gram determinant of a jointly C3 ray map gives a C2 square-root density on the open jet strip. -/
def schauder_density_regular_of_smooth_ray_positive_gram : Prop :=
  ∀ (dim amb : ℕ) (domain : Set (Cartan.Vec dim)) (chart : Cartan.Vec dim → Cartan.Vec amb) (normal : Cartan.Vec amb → Cartan.Vec amb), IsOpen domain → ContDiffOn ℝ 3 (Cartan.PatchRayGram.ray chart (normal ∘ chart)) (Cartan.PatchRayGram.rayDomain domain) → (∀ jet ∈ Cartan.PhysicalSchauderVariation.jetStrip domain, 0 < Cartan.PatchRayGram.gramDet chart normal jet) → ContDiffOn ℝ 2 (Cartan.PhysicalSchauderAtlas.density chart normal) (Cartan.PhysicalSchauderVariation.jetStrip domain)

end Cartan.Spec
