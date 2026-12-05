import Cartan.Defs
import Cartan.Lib.BindingDiskAngularInversion

namespace Cartan.Spec

/-- On a uniform subcollar the divided physical disk equation is signed, brackets zero on the height window, and has angle derivative at least one half. Its fixed-angle slope in the center metric is at most one over 240000. -/
def folded_binding_divided_equation_bounds : Prop :=
  ∀ (moving : Cartan.MovingData) (param : ℝ), 0 < param → Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, (∀ band, ContDiff ℝ Cartan.Round.smoothOrder (rows band)) → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → Cartan.FoldedBindingCollar.PolarFrame param sectionMap → ∀ diskWidth > (0 : ℝ), ∀ bound > (0 : ℝ), ∀ limit > (0 : ℝ), ∃ width > (0 : ℝ), width ≤ limit ∧ ∀ scalar : Cartan.Vec 5 → ℝ, Cartan.BindingDiskAngularInversion.DiskBounds diskWidth bound scalar → Cartan.BindingDiskAngularInversion.EquationBounds param sectionMap width (Cartan.BindingDiskAngularInversion.dividedEquation param sectionMap scalar)

end Cartan.Spec
