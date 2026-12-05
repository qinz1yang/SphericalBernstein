import Cartan.Defs
import Cartan.Lib.AxialFocalWeightedEuler

namespace Cartan.Spec

/-- In signed radius and focal distance, the graph area and center normalizer have the same polar weight after the log-radius change of variables. The remaining mass is positive and continuous, and the graph density after division is jointly twice continuously differentiable in position, height and slope, convex in slope, and has zero normal momentum on each reflection face at zero normal slope. -/
def folded_axial_focal_area_factorization : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ site ∈ Cartan.AxialFocalWeightedEuler.sites, ∃ domain : Set (ℝ × ℝ), IsOpen domain ∧ Cartan.AxialFocalWeightedEuler.coordinates site ∈ domain ∧ ∃ (density : Cartan.AxialFocalWeightedEuler.Density) (mass : ℝ × ℝ → ℝ), Cartan.AxialFocalWeightedEuler.RegularDensity domain density mass ∧ Cartan.AxialFocalWeightedEuler.Factors (Cartan.Folded.sectionSlice sectionMap) param (dim - 1) domain density mass

end Cartan.Spec
