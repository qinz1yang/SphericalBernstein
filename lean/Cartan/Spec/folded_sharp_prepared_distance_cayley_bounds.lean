import Cartan.Defs
import Cartan.Lib.FoldedSharpDistanceCharts

namespace Cartan.Spec

/-- Given the fitted positive chamber bounds, one preparation cutoff gives regular Cayley charts with positive definite metric and the three relaxed coordinate bounds on both open half chambers. The cutoff applies to all log radii and permitted offsets. -/
def folded_sharp_prepared_distance_cayley_bounds : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → (∀ logq label amplitude : ℝ, label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6) → |amplitude| ≤ 1 / 2 ^ 22 → Cartan.FoldedSharpDistanceCharts.BoundsAt (Cartan.tubeMetric (Cartan.angularSlice moving param) param) ![logq, label, amplitude, 0, 0, 0] (13 / 10) 12 1536) → Cartan.SharpContinuation.FineCenters moving dim (fun rows _ => let points := Cartan.Folded.sectionSlice (Cartan.Folded.roundSection moving rows); ∀ logq label amplitude : ℝ, |label| ∈ Set.Ioo (0 : ℝ) (Real.pi / 6) → |amplitude| < 1 / 2 ^ 22 → let coord : Cartan.Coords 6 := ![logq, label, amplitude, 0, 0, 0]; ContDiffAt ℝ 3 (Cartan.tubeChart points) coord ∧ (Cartan.tubeMetric points param coord).PosDef ∧ Cartan.FoldedSharpDistanceCharts.BoundsAt (Cartan.tubeMetric points param) coord (1301 / 1000) (1201 / 100) 1537)

end Cartan.Spec
