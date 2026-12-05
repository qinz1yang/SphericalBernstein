import Cartan.Defs
import Cartan.Lib.FoldedAreaWindow
import Cartan.Lib.FoldedCenterPreparation

namespace Cartan.Spec

/-- If the base graph and both positive window patches have finite area, the real Hausdorff area difference between the varied and base graphs equals twice the difference between their positive window areas. -/
def folded_signed_window_area_excision : Prop :=
  ∀ (dim : ℕ), 8 ≤ dim → ∀ moving : Cartan.MovingData, let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ height : Cartan.Field ℝ, ContinuousOn (Function.uncurry height) (Set.prod Set.univ Cartan.SharpContinuation.labels) → (∀ time label, label ∈ Cartan.SharpContinuation.labels → height time (-label) = -height time label) → (∀ time label, label ∈ Cartan.SharpContinuation.labels → |height time label| ≤ 1 / 2 ^ 18) → Cartan.area (Cartan.SharpContinuation.graphRange dim sectionMap height) < ⊤ → ∀ (test : Cartan.Folded.chamberTests) (window : Cartan.FoldedAreaWindow.Window), tsupport test.val ⊆ window.sites → ∀ amp : ℝ, let varied := Cartan.FoldedChamberAreaPath.oddLine height test amp; (∀ time label, label ∈ Cartan.SharpContinuation.labels → |varied time label| ≤ 1 / 2 ^ 18) → let patch := fun field => Cartan.FoldedEndpointOrbits.positiveSamples dim (window.chart param sectionMap field); Cartan.area (patch height) < ⊤ → Cartan.area (patch varied) < ⊤ → (Cartan.area (Cartan.SharpContinuation.graphRange dim sectionMap varied)).toReal - (Cartan.area (Cartan.SharpContinuation.graphRange dim sectionMap height)).toReal = 2 * ((Cartan.area (patch varied)).toReal - (Cartan.area (patch height)).toReal)

end Cartan.Spec
