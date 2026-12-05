import Cartan.Defs
import Cartan.Lib.FoldedContactNormalVariation

namespace Cartan.Spec

/-- At each regular point a single orientation works for every smooth graph in the height range there. Its signed speed times relative density is that orientation times the physical radius and the four angular stretches. -/
def folded_parallel_signed_speed_density : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ logq label : ℝ, label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6) → ∃ orientation : ℝ, |orientation| = 1 ∧ ∀ height : Cartan.Field ℝ, Cartan.SharpContinuation.ChamberSmooth height → |height logq label| ≤ 1 / 2 ^ 23 → Cartan.FoldedContactNormalVariation.signedSpeedDensity param sectionMap height logq label = orientation * Cartan.FoldedContactNormalVariation.parallelWeight param sectionMap logq label (height logq label)

end Cartan.Spec
