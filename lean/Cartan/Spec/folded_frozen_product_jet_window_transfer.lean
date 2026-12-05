import Cartan.Defs
import Cartan.Lib.FoldedFrozenJetWindow

namespace Cartan.Spec

/-- Uniform control of the two factor jets and the active inverse metric on a window gives uniform control of the frozen absolute value and intrinsic gradient length there by the product rule and finite-dimensional continuity. -/
def folded_frozen_product_jet_window_transfer : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ) (radius : ℝ), let param := Cartan.SharpContinuation.parameter dim; Cartan.FoldedFrozenJetWindow.FirstJetControl moving dim radius (Cartan.FoldedFrozenJetWindow.numerator dim) → Cartan.FoldedFrozenJetWindow.FirstJetControl moving dim radius (Cartan.FoldedFrozenJetWindow.reciprocalRatio param) → Cartan.FoldedFrozenJetWindow.BoundedControl moving dim radius (Cartan.FoldedFrozenJetWindow.activeCometric param) → ∀ loss : ℝ, 0 < loss → Cartan.SharpContinuation.FineCenters moving dim (fun rows _ => ∀ site ∈ Cartan.FoldedFrozenJetWindow.window radius, let actual := Cartan.FoldedFrozenJetWindow.readings dim (Cartan.Folded.roundSection moving rows) site; let fitted := Cartan.FoldedFrozenJetWindow.readings dim (Cartan.FoldedFrozenJetWindow.fittedSection moving dim) site; |actual.1 - fitted.1| ≤ loss ∧ |actual.2 - fitted.2| ≤ loss)

end Cartan.Spec
