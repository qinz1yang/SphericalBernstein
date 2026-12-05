import Cartan.Defs
import Cartan.Lib.FoldedSharpDistanceCharts

namespace Cartan.Spec

/-- On a compact log-radius window the fitted metric bounds below a positive multiple of the sum of squared coordinate components, with the last component multiplied by its distance to the positive chamber wall before squaring. -/
def folded_sharp_cayley_fitted_wall_weight_lower : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ window : Set ℝ, IsCompact window → ∃ lower : ℝ, 0 < lower ∧ ∀ logq label amplitude : ℝ, logq ∈ window → label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6) → |amplitude| < 1 / 2 ^ 22 → let coord : Cartan.Coords 6 := ![logq, label, amplitude, 0, 0, 0]; let scale : Cartan.Coords 6 := fun index => if index = 5 then Real.pi / 6 - label else 1; ∀ weights : Cartan.Coords 6, lower * (∑ index, (scale index * weights index) ^ 2) ≤ Cartan.quadratic (Cartan.tubeMetric (Cartan.angularSlice moving param) param coord) weights

end Cartan.Spec
