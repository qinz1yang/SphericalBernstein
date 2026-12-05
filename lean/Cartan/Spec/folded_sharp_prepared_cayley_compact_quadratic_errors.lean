import Cartan.Defs
import Cartan.Lib.FoldedSharpDistanceCharts

namespace Cartan.Spec

/-- On every compact log-radius window, the prepared and fitted metric and height-Hessian quadratic forms differ by at most the prescribed relative error for sufficiently fine centers. -/
def folded_sharp_prepared_cayley_compact_quadratic_errors : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ window : Set ℝ, IsCompact window → ∀ error : ℝ, 0 < error → Cartan.SharpContinuation.FineCenters moving dim (fun rows _ => let prepared := Cartan.tubeMetric (Cartan.Folded.sectionSlice (Cartan.Folded.roundSection moving rows)) param; let fitted := Cartan.tubeMetric (Cartan.angularSlice moving param) param; ∀ logq label amplitude : ℝ, logq ∈ window → label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6) → |amplitude| < 1 / 2 ^ 22 → let coord : Cartan.Coords 6 := ![logq, label, amplitude, 0, 0, 0]; (∀ weights, |Cartan.quadratic (fitted coord) weights - Cartan.quadratic (prepared coord) weights| ≤ error * Cartan.quadratic (prepared coord) weights) ∧ (∀ weights, |Cartan.quadratic (Cartan.FoldedSharpDistanceCharts.heightHessian fitted coord) weights - Cartan.quadratic (Cartan.FoldedSharpDistanceCharts.heightHessian prepared coord) weights| ≤ error * Cartan.quadratic (prepared coord) weights))

end Cartan.Spec
