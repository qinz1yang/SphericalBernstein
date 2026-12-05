import Cartan.Defs
import Cartan.Lib.BindingDiskAngularInversion

namespace Cartan.Spec

/-- A common first-jet estimate gives strict opposite signs at the two height endpoints and angle derivative at least one half throughout the closed window, uniformly at all signed labels on one collar. -/
def binding_divided_height_window_estimates : Prop :=
  ∀ (moving : Cartan.MovingData) (param : ℝ), 0 < param → Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, (∀ band, ContDiff ℝ Cartan.Round.smoothOrder (rows band)) → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → Cartan.FoldedBindingCollar.PolarFrame param sectionMap → ∀ diskWidth > (0 : ℝ), ∀ bound > (0 : ℝ), ∃ width > (0 : ℝ), ∀ scalar : Cartan.Vec 5 → ℝ, (∀ matrix ∈ Metric.ball (0 : Cartan.Vec 5) diskWidth, DifferentiableAt ℝ scalar matrix ∧ ‖fderiv ℝ scalar matrix‖ ≤ bound * ‖matrix‖ ∧ |scalar matrix| ≤ bound * ‖matrix‖ ^ 2) → let equation := Cartan.BindingDiskAngularInversion.dividedEquation param sectionMap scalar; ∀ site ∈ Cartan.BindingDiskAngularInversion.sites param width Cartan.SharpContinuation.labels, (equation (site, -(1 / 2 ^ 23)) < 0 ∧ 0 < equation (site, 1 / 2 ^ 23)) ∧ ∀ amp ∈ Cartan.BindingDiskAngularInversion.heightWindow, ∃ rate : ℝ, HasDerivAt (fun value => equation (site, value)) rate amp ∧ 1 / 2 ≤ rate

end Cartan.Spec
