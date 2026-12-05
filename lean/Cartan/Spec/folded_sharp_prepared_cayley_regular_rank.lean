import Cartan.Defs
import Cartan.Lib.FoldedSharpDistanceCharts

namespace Cartan.Spec

/-- One preparation cutoff gives C³ regularity and positive definite Cayley metrics at all regular signed samples. -/
def folded_sharp_prepared_cayley_regular_rank : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → Cartan.SharpContinuation.FineCenters moving dim (fun rows _ => let points := Cartan.Folded.sectionSlice (Cartan.Folded.roundSection moving rows); ∀ logq label amplitude : ℝ, |label| ∈ Set.Ioo (0 : ℝ) (Real.pi / 6) → |amplitude| < 1 / 2 ^ 22 → let coord : Cartan.Coords 6 := ![logq, label, amplitude, 0, 0, 0]; ContDiffAt ℝ 3 (Cartan.tubeChart points) coord ∧ (Cartan.tubeMetric points param coord).PosDef)

end Cartan.Spec
