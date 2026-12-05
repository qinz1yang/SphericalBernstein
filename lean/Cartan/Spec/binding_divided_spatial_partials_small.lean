import Cartan.Defs
import Cartan.Lib.BindingDiskAngularInversion

namespace Cartan.Spec

/-- The two coordinate derivatives of the divided equation at fixed angle become uniformly small on a shrinking positive chamber collar, for all disk functions satisfying the common first-jet estimate. -/
def binding_divided_spatial_partials_small : Prop :=
  ∀ param > (0 : ℝ), ∀ sectionMap : Cartan.Field (Cartan.Vec 4), Cartan.FoldedBindingCollar.PolarFrame param sectionMap → ∀ diskWidth > (0 : ℝ), ∀ bound > (0 : ℝ), ∀ error > (0 : ℝ), ∃ width > (0 : ℝ), ∀ scalar : Cartan.Vec 5 → ℝ, (∀ matrix ∈ Metric.ball (0 : Cartan.Vec 5) diskWidth, DifferentiableAt ℝ scalar matrix ∧ ‖fderiv ℝ scalar matrix‖ ≤ bound * ‖matrix‖ ∧ |scalar matrix| ≤ bound * ‖matrix‖ ^ 2) → ∀ site ∈ Cartan.BindingDiskAngularInversion.sites param width (Set.Ioo (0 : ℝ) (Real.pi / 6)), ∀ amp ∈ Cartan.BindingDiskAngularInversion.heightWindow, let field := fun logq label => Cartan.BindingDiskAngularInversion.dividedEquation param sectionMap scalar ((logq, label), amp); |Cartan.derivAxis 0 field site.1 site.2| + |Cartan.derivAxis 1 field site.1 site.2| ≤ error

end Cartan.Spec
