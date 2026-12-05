import Cartan.Defs
import Cartan.Lib.PatchRayGram

namespace Cartan.Spec

/-- At every slope the graph tangents are the images of independent vectors under the injective joint ray derivative, so their Gram determinant is positive. -/
def schauder_slope_gram_positive_of_ray_rank : Prop :=
  ∀ (dim amb : ℕ) (domain : Set (Cartan.Vec dim)) (chart : Cartan.Vec dim → Cartan.Vec amb) (normal : Cartan.Vec amb → Cartan.Vec amb), IsOpen domain → (∀ point ∈ Cartan.PatchRayGram.rayDomain domain, DifferentiableAt ℝ (Cartan.PatchRayGram.ray chart (normal ∘ chart)) point) → (∀ point ∈ Cartan.PatchRayGram.rayDomain domain, Function.Injective (fderiv ℝ (Cartan.PatchRayGram.ray chart (normal ∘ chart)) point)) → ∀ jet ∈ Cartan.PhysicalSchauderVariation.jetStrip domain, 0 < Cartan.PatchRayGram.gramDet chart normal jet

end Cartan.Spec
