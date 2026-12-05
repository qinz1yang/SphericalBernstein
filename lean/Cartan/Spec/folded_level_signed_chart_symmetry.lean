import Cartan.Defs
import Cartan.Lib.FoldedSharpTubeLevelChart
import Cartan.Lib.FoldedCenterPreparation

namespace Cartan.Spec

/-- Simultaneous reversal of the label and normal offset preserves the meridian coefficient and the dual length of its differential on either open half chamber. -/
def folded_level_signed_chart_symmetry : Prop :=
  ∀ (moving : Cartan.MovingData) (param : ℝ), 0 < param → Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → let points := Cartan.Folded.sectionSlice sectionMap; ∀ logq label : ℝ, |label| ∈ Set.Ioo (0 : ℝ) (Real.pi / 6) → ∀ amplitude : ℝ, |amplitude| < 1 / 2 ^ 22 → Cartan.FoldedSharpTubeLevelChart.value points param logq label amplitude = Cartan.FoldedSharpTubeLevelChart.value points param logq (-label) (-amplitude) ∧ Cartan.FoldedSharpTubeLevelChart.dualLength points param logq label amplitude = Cartan.FoldedSharpTubeLevelChart.dualLength points param logq (-label) (-amplitude)

end Cartan.Spec
