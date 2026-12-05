import Cartan.Defs
import Cartan.Lib.FoldedCoreSlabModel
import Cartan.Lib.FoldedContactNormalVariation

namespace Cartan.Spec

/-- At an unrotated positive regular graph sample, the absolute weighted cylinder mean equals the absolute physical graph trace times the nonaxial radius. The zero-angle parallel weight is this radius. -/
def folded_buffer_meridian_mean_conversion : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ height : Cartan.Field ℝ, Cartan.SharpContinuation.ChamberSmooth height → ∀ graph : Cartan.AngularCylinder.LevelGraph 6, Cartan.FoldedCoreSlab.Presents param sectionMap height graph → ∀ logq : ℝ, Real.exp logq ∈ Set.Icc (1 / 3) 12 → ∀ label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6), |height logq label| ≤ 1 / 2 ^ 23 → let point := Cartan.FoldedCoreSlab.ray param sectionMap logq label (height logq label) 1; |Cartan.AngularCylinder.weightedMean (Cartan.AngularCylinder.radialDrift param) graph.defining point| = |Cartan.FoldedContactNormalVariation.parallelWeight param sectionMap logq label 0 * Cartan.FoldedContactNormalVariation.graphTrace dim sectionMap height logq label|

end Cartan.Spec
