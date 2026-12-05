import Cartan.Defs
import Cartan.Lib.FoldedCoreSlabModel
import Cartan.Lib.FoldedCenterPreparation

namespace Cartan.Spec

/-- For a continuous odd small height, a bound on the absolute mean of its positive regular meridian extends by isometry and continuity to every point of the presented buffered carrier. -/
def folded_buffer_signed_mean_extension : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ height : Cartan.Field ℝ, ContinuousOn (Function.uncurry height) (Set.univ ×ˢ Cartan.SharpContinuation.labels) → (∀ logq label, label ∈ Cartan.SharpContinuation.labels → height logq (-label) = -height logq label) → (∀ logq label, label ∈ Cartan.SharpContinuation.labels → |height logq label| ≤ 1 / 2 ^ 23) → ∀ graph : Cartan.AngularCylinder.LevelGraph 6, Cartan.FoldedCoreSlab.Presents param sectionMap height graph → ∀ bound : ℝ, (∀ logq : ℝ, Real.exp logq ∈ Set.Icc (1 / 3) 12 → ∀ label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6), let point := Cartan.FoldedCoreSlab.ray param sectionMap logq label (height logq label) 1; |Cartan.AngularCylinder.weightedMean (Cartan.AngularCylinder.radialDrift param) graph.defining point| ≤ bound) → ∀ point ∈ Cartan.FoldedCoreSlab.bufferCarrier param graph, |Cartan.AngularCylinder.weightedMean (Cartan.AngularCylinder.radialDrift param) graph.defining point| ≤ bound

end Cartan.Spec
