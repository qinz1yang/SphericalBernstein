import Cartan.Defs
import Cartan.Lib.FoldedFrozenJetWindow

namespace Cartan.Spec

/-- On each bounded log-radius window the reciprocal parallel volume ratio has a bounded fitted first jet and uniformly close prepared first jets in log-radius, label and height. -/
def folded_frozen_reciprocal_ratio_window_jet : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → Cartan.Folded.CylinderBounds moving param → ∀ radius : ℝ, 0 < radius → Cartan.FoldedFrozenJetWindow.FirstJetControl moving dim radius (Cartan.FoldedFrozenJetWindow.reciprocalRatio param)

end Cartan.Spec
