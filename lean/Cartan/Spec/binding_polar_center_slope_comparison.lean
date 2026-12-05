import Cartan.Defs
import Cartan.Lib.BindingDiskAngularInversion

namespace Cartan.Spec

/-- Near the binding the center dual norm of any field is at most three times the sum of its absolute log-radius and label derivatives on the open positive chamber. -/
def binding_polar_center_slope_comparison : Prop :=
  ∀ param > (0 : ℝ), ∀ sectionMap : Cartan.Field (Cartan.Vec 4), Cartan.FoldedBindingCollar.PolarFrame param sectionMap → ∃ width > (0 : ℝ), ∀ site ∈ Cartan.BindingDiskAngularInversion.sites param width (Set.Ioo (0 : ℝ) (Real.pi / 6)), ∀ field : Cartan.Field ℝ, √(Cartan.SharpContinuation.slopeSq param sectionMap field site.1 site.2) ≤ 3 * (|Cartan.derivAxis 0 field site.1 site.2| + |Cartan.derivAxis 1 field site.1 site.2|)

end Cartan.Spec
