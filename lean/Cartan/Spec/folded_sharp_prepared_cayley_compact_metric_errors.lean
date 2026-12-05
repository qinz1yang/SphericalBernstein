import Cartan.Defs
import Cartan.Lib.FoldedSharpDistanceCharts

namespace Cartan.Spec

/-- On any fixed compact radial window the inverse height entry and third contraction have uniformly small absolute errors. The two quadratic forms have errors small relative to the prepared metric, uniformly up to the chamber walls. -/
def folded_sharp_prepared_cayley_compact_metric_errors : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ window : Set ℝ, IsCompact window → ∀ error : ℝ, 0 < error → Cartan.SharpContinuation.FineCenters moving dim (fun rows _ => let prepared := Cartan.tubeMetric (Cartan.Folded.sectionSlice (Cartan.Folded.roundSection moving rows)) param; let fitted := Cartan.tubeMetric (Cartan.angularSlice moving param) param; ∀ logq label amplitude : ℝ, logq ∈ window → label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6) → |amplitude| < 1 / 2 ^ 22 → let coord : Cartan.Coords 6 := ![logq, label, amplitude, 0, 0, 0]; |(prepared coord)⁻¹ 2 2 - (fitted coord)⁻¹ 2 2| ≤ error ∧ |Cartan.FoldedSharpDistanceCharts.heightThirdSq prepared coord - Cartan.FoldedSharpDistanceCharts.heightThirdSq fitted coord| ≤ error ∧ ∀ weights, |Cartan.quadratic (fitted coord) weights - Cartan.quadratic (prepared coord) weights| ≤ error * Cartan.quadratic (prepared coord) weights ∧ |Cartan.quadratic (Cartan.FoldedSharpDistanceCharts.heightHessian fitted coord) weights - Cartan.quadratic (Cartan.FoldedSharpDistanceCharts.heightHessian prepared coord) weights| ≤ error * Cartan.quadratic (prepared coord) weights)

end Cartan.Spec
