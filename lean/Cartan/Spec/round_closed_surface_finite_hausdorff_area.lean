import Cartan.Defs
import Cartan.Spec.round_patch_hausdorff_area_formula

namespace Cartan.Spec

/-- The patch Hausdorff area formula gives finite Hausdorff mass for every closed surface in the stated dimensions. -/
def round_closed_surface_finite_hausdorff_area : Prop :=
  Cartan.Spec.round_patch_hausdorff_area_formula → ∀ (k : ℕ) (surface : Set (Cartan.Sphere (k + 5))), Cartan.Round.ClosedSurface (k + 4) surface → Cartan.area surface < ⊤

end Cartan.Spec
