import Cartan.Defs
import Cartan.Lib.FoldedCenterPreparation
import Cartan.Lib.FoldedChamberAreaPath

namespace Cartan.Spec

/-- A compactly supported chamber test lifts by odd reflection to a signed deformation of the buffered graph. At all sufficiently small amplitudes the varied set equals the graph of that exact odd height path. -/
def folded_signed_test_graph_realization : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ height : Cartan.Field ℝ, ContinuousOn (Function.uncurry height) (Set.prod Set.univ Cartan.SharpContinuation.labels) → Cartan.SharpContinuation.ChamberSmooth height → (∀ logq label, label ∈ Cartan.SharpContinuation.labels → height logq (-label) = -height logq label) → (∀ logq label, label ∈ Cartan.SharpContinuation.labels → |height logq label| ≤ 1 / 2 ^ 23) → ∀ test : Cartan.Folded.chamberTests, let surface := Cartan.SharpContinuation.graphRange dim sectionMap height; ∃ family, Cartan.Polar.SignedDeformation surface family ∧ Filter.EventuallyEq (nhds (0 : ℝ)) (Cartan.Polar.variedSurface surface family) (fun amp => Cartan.SharpContinuation.graphRange dim sectionMap (Cartan.FoldedChamberAreaPath.oddLine height test amp))

end Cartan.Spec
