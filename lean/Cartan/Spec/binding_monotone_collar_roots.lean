import Cartan.Defs
import Cartan.Lib.BindingDiskAngularInversion

namespace Cartan.Spec

/-- A bracketed transverse scalar equation with these symmetry and slope estimates selects a continuous signed root on the closed labels, smooth on the open positive chamber. The root satisfies the closed height and slope bounds. -/
def binding_monotone_collar_roots : Prop :=
  ∀ (param : ℝ) (sectionMap : Cartan.Field (Cartan.Vec 4)) (width : ℝ) (equation : Cartan.BindingDiskAngularInversion.Equation), 0 < param → 0 < width → Cartan.BindingDiskAngularInversion.EquationBounds param sectionMap width equation → ∃ angle : Cartan.Field ℝ, Cartan.BindingDiskAngularInversion.CollarRoot param sectionMap width equation angle

end Cartan.Spec
