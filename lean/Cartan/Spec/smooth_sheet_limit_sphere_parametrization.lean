import Cartan.Defs
import Cartan.Lib.FoldedGateSheetLimits

namespace Cartan.Spec

/-- A compact smooth single-sheet limit of images of smoothly embedded standard spheres is itself the image of a smooth embedding of the same standard sphere. -/
def smooth_sheet_limit_sphere_parametrization : Prop :=
  ∀ (dim : ℕ) (surfaces : ℕ → Cartan.FoldedGateImages.Surface dim) (limit : Cartan.FoldedGateImages.Surface dim), (∀ index, Cartan.FoldedCenterPreparation.SphereImage dim (surfaces index : Set (Cartan.Sphere (dim + 5)))) → Cartan.FoldedGateSheetLimits.SmoothSheetLimit surfaces limit → Cartan.FoldedCenterPreparation.SphereImage dim (limit : Set (Cartan.Sphere (dim + 5)))

end Cartan.Spec
