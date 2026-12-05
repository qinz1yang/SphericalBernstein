import Cartan.Defs
import Cartan.Lib.BindingPolarChamber

namespace Cartan.Spec

/-- The length of each diagonal physical sample equals its input radius. Its matrix has the appropriate repeated eigenvalue at each of the two focal walls, for every angular height. -/
def binding_polar_meridian_norm_and_walls : Prop :=
  ∀ (moving : Cartan.MovingData) (param : ℝ) (rows : Cartan.Folded.BandRows), 0 < param → Cartan.Folded.BufferedTube moving param → Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ (polar : Cartan.FoldedBindingCollar.PolarFrame param sectionMap) (width : ℝ), 0 < width → width < polar.width → ∀ height : Cartan.Field ℝ, let profile := Cartan.BindingPolarChamber.meridian param sectionMap height; (∀ radial ∈ Set.Icc 0 width, ∀ label ∈ Cartan.SharpContinuation.labels, ‖profile radial label‖ = radial) ∧ Cartan.BindingPolarChamber.FocalWalls width profile

end Cartan.Spec
