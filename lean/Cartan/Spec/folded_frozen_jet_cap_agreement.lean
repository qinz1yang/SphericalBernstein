import Cartan.Defs
import Cartan.Lib.FoldedFrozenJetWindow

namespace Cartan.Spec

/-- Outside one bounded log-radius interval, the frozen absolute value and intrinsic gradient length of every sufficiently fine prepared section equal the corresponding fitted readings on all regular rays. -/
def folded_frozen_jet_cap_agreement : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → Cartan.Folded.BufferedTube moving (Cartan.SharpContinuation.parameter dim) → ∃ radius : ℝ, 0 < radius ∧ Cartan.SharpContinuation.FineCenters moving dim (fun rows _ => ∀ site : Cartan.Coords 3, Cartan.FoldedFrozenJetWindow.Regular site → radius < |site 0| → Cartan.FoldedFrozenJetWindow.readings dim (Cartan.Folded.roundSection moving rows) site = Cartan.FoldedFrozenJetWindow.readings dim (Cartan.FoldedFrozenJetWindow.fittedSection moving dim) site)

end Cartan.Spec
