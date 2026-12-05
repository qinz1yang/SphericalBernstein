import Cartan.Defs
import Cartan.Lib.FoldedSharpDistanceCharts

namespace Cartan.Spec

/-- Outside a fixed compact window of log radii, sufficiently finely prepared positive Cayley metric germs equal the fitted germs. -/
def folded_sharp_prepared_cayley_cap_metric_germs : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∃ window : Set ℝ, IsCompact window ∧ Cartan.SharpContinuation.FineCenters moving dim (fun rows _ => let points := Cartan.Folded.sectionSlice (Cartan.Folded.roundSection moving rows); ∀ logq label amplitude : ℝ, logq ∉ window → label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6) → |amplitude| < 1 / 2 ^ 22 → let coord : Cartan.Coords 6 := ![logq, label, amplitude, 0, 0, 0]; (Cartan.tubeMetric points param) =ᶠ[nhds coord] (Cartan.tubeMetric (Cartan.angularSlice moving param) param))

end Cartan.Spec
