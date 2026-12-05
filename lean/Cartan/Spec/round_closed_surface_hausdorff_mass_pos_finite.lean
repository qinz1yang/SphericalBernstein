import Cartan.Defs
import Cartan.Lib.RoundPatchCalculus
import Cartan.Spec.round_patch_hausdorff_area_formula

namespace Cartan.Spec

/-- Assuming the chart area formula, a nonempty compact embedded round hypersurface has positive and finite Hausdorff area: one patch gives positive mass and finitely many shrunk patch balls cover it with finite mass. -/
def round_closed_surface_hausdorff_mass_pos_finite : Prop :=
  Cartan.Spec.round_patch_hausdorff_area_formula → ∀ (k : ℕ) (surface : Set (Cartan.Sphere (k + 5))), Cartan.Round.ClosedSurface (k + 4) surface → 0 < Cartan.area surface ∧ Cartan.area surface < ⊤

end Cartan.Spec
