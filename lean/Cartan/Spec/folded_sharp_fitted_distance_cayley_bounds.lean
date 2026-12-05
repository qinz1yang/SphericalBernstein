import Cartan.Defs
import Cartan.Lib.FoldedSharpDistanceCharts

namespace Cartan.Spec

/-- In a fitted positive chamber the inverse metric entry for height is at most the square of 13/10. Together with the certified Hessian form and third tensor contraction this gives the three fitted coordinate bounds on the closed height band. -/
def folded_sharp_fitted_distance_cayley_bounds : Prop :=
  ∀ (moving : Cartan.MovingData) (param : ℝ), 0 < param → Cartan.Folded.BufferedTube moving param → Cartan.Folded.CylinderBounds moving param → ∀ logq label amplitude : ℝ, label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6) → |amplitude| ≤ 1 / 2 ^ 22 → Cartan.FoldedSharpDistanceCharts.BoundsAt (Cartan.tubeMetric (Cartan.angularSlice moving param) param) ![logq, label, amplitude, 0, 0, 0] (13 / 10) 12 1536

end Cartan.Spec
