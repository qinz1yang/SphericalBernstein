import Cartan.Defs
import Cartan.Lib.FoldedFrozenJetWindow

namespace Cartan.Spec

/-- On each bounded log-radius window the radius-weighted zero-height physical trace has a bounded fitted coordinate first jet. Its prepared first jets converge uniformly through regular labels approaching either boundary. -/
def folded_frozen_weighted_trace_window_jet : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → Cartan.Folded.BufferedTube moving (Cartan.SharpContinuation.parameter dim) → ∀ radius : ℝ, 0 < radius → Cartan.FoldedFrozenJetWindow.FirstJetControl moving dim radius (Cartan.FoldedFrozenJetWindow.numerator dim)

end Cartan.Spec
