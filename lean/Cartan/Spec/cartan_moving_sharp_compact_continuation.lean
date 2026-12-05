import Cartan.Defs
import Cartan.Lib.FoldedForcingAndIndex
import Cartan.Lib.FoldedBufferedTube
import Cartan.Lib.FoldedSignedContinuation

namespace Cartan.Spec

/-- Propositions 11 and 13 and Corollary 14 continue a chosen smoothed center to a smooth embedded minimal sphere along signed angular graphs satisfying its prescribed trace equation. The endpoint range has the required symmetries and admits a strictly negative signed second area variation supported in the regular band. -/
def cartan_moving_sharp_compact_continuation : Prop :=
  ∀ (moving : Cartan.MovingData) (k : ℕ), 8 ≤ k → let param := 3 / ((k : ℝ) - 1); Cartan.Folded.compactForceBounds moving param → Cartan.Folded.signedIndexBounds moving param → Cartan.Folded.BufferedTube moving param → Cartan.Folded.CylinderBounds moving param → Cartan.Folded.smoothCenters moving k → ∀ tolerance : ℝ, 0 < tolerance → ∃ endpoint : Cartan.Sphere (k + 4) → Cartan.Sphere (k + 5), Cartan.Folded.signedGraphPath moving k tolerance endpoint ∧ Cartan.Round.Embedding (dim := k + 4) endpoint ∧ Cartan.Round.Minimal (k + 4) (Cartan.Round.inSpace (Set.range endpoint)) ∧ Cartan.invariant (Set.range endpoint) ∧ Cartan.exchangesSides (Set.range endpoint) ∧ Cartan.Polar.NegativeSignedVariation (Set.range endpoint)

end Cartan.Spec
