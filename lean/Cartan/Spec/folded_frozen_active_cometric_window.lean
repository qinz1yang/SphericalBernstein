import Cartan.Defs
import Cartan.Lib.FoldedFrozenJetWindow

namespace Cartan.Spec

/-- On each bounded log-radius window the first three by three block of the inverse tube metric is bounded for the fitted section and uniformly close for fine prepared sections, even on regular rays approaching the focal wall. -/
def folded_frozen_active_cometric_window : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → Cartan.Folded.BufferedTube moving (Cartan.SharpContinuation.parameter dim) → ∀ radius : ℝ, 0 < radius → Cartan.FoldedFrozenJetWindow.BoundedControl moving dim radius (Cartan.FoldedFrozenJetWindow.activeCometric (Cartan.SharpContinuation.parameter dim))

end Cartan.Spec
