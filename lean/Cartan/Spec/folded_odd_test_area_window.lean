import Cartan.Defs
import Cartan.Lib.FoldedAreaWindow

namespace Cartan.Spec

/-- Enclose the test support in one relatively compact positive log-coordinate rectangle. On a neighborhood of zero the odd height line is smooth on the chamber and stays in the buffered height interval on all signed labels. -/
def folded_odd_test_area_window : Prop :=
  ∀ (height : Cartan.Field ℝ) (test : Cartan.Folded.chamberTests), Cartan.SharpContinuation.ChamberSmooth height → (∀ time label, label ∈ Cartan.SharpContinuation.labels → |height time label| ≤ 1 / 2 ^ 23) → ∃ window : Cartan.FoldedAreaWindow.Window, tsupport test.val ⊆ window.sites ∧ Filter.Eventually (fun amp : ℝ => let varied := Cartan.FoldedChamberAreaPath.oddLine height test amp; Cartan.SharpContinuation.ChamberSmooth varied ∧ ∀ time label, label ∈ Cartan.SharpContinuation.labels → |varied time label| ≤ 1 / 2 ^ 18) (nhds (0 : ℝ))

end Cartan.Spec
