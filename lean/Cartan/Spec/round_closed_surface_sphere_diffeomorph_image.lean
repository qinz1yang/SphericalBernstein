import Cartan.Defs
import Cartan.Lib.RoundPatchCalculus

namespace Cartan.Spec

/-- The image of a closed embedded round hypersurface under a smooth diffeomorphism of the sphere is again a closed embedded round hypersurface: composing each patch with the diffeomorphism gives a patch of the image. -/
def round_closed_surface_sphere_diffeomorph_image : Prop :=
  ∀ (k : ℕ) (surface : Set (Cartan.Sphere (k + 5))), Cartan.Round.ClosedSurface (k + 4) surface → ∀ map : Diffeomorph (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin (k + 5)))) (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin (k + 5)))) (Cartan.Sphere (k + 5)) (Cartan.Sphere (k + 5)) Cartan.Round.smoothOrder, Cartan.Round.ClosedSurface (k + 4) (map '' surface)

end Cartan.Spec
