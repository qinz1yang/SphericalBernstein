import Cartan.Defs
import Cartan.Lib.FoldedCenterPreparation
import Cartan.Lib.FoldedChamberAreaPath

namespace Cartan.Spec

/-- For small amplitudes the change in finite Hausdorff area along the odd height path is the positive dimension normalization times its integrated contact density increment. -/
def folded_graph_hausdorff_area_increment : Prop :=
  ∀ dim : ℕ, 8 ≤ dim → ∃ factor : ℝ, 0 < factor ∧ ∀ moving : Cartan.MovingData, let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ height : Cartan.Field ℝ, ContinuousOn (Function.uncurry height) (Set.prod Set.univ Cartan.SharpContinuation.labels) → Cartan.SharpContinuation.ChamberSmooth height → (∀ logq label, label ∈ Cartan.SharpContinuation.labels → height logq (-label) = -height logq label) → (∀ logq label, label ∈ Cartan.SharpContinuation.labels → |height logq label| ≤ 1 / 2 ^ 23) → let surface := Cartan.SharpContinuation.graphRange dim sectionMap height; Cartan.area surface < ⊤ → ∀ test : Cartan.Folded.chamberTests, Filter.EventuallyEq (nhds (0 : ℝ)) (fun amp => (Cartan.area (Cartan.SharpContinuation.graphRange dim sectionMap (Cartan.FoldedChamberAreaPath.oddLine height test amp))).toReal) (fun amp => (Cartan.area surface).toReal + factor * Cartan.FoldedChamberAreaPath.contactIncrement param sectionMap height test amp)

end Cartan.Spec
