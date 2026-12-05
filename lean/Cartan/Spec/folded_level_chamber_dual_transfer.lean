import Cartan.Defs
import Cartan.Lib.FoldedSharpTubeLevelChart

namespace Cartan.Spec

/-- At a positive regular label the smoothed coefficient differential in its own inverse tube metric has length at most the corresponding fitted length plus one, uniformly in time and offset. -/
def folded_level_chamber_dual_transfer : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → Cartan.Folded.CylinderBounds moving param → Cartan.SharpContinuation.FineCenters moving dim (fun rows _ => let points := Cartan.Folded.sectionSlice (Cartan.Folded.roundSection moving rows); ∀ logq label : ℝ, label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6) → ∀ amplitude : ℝ, |amplitude| < 1 / 2 ^ 22 → Cartan.FoldedSharpTubeLevelChart.dualLength points param logq label amplitude ≤ Cartan.FoldedSharpTubeLevelChart.dualLength (Cartan.angularSlice moving param) param logq label amplitude + 1)

end Cartan.Spec
