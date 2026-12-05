import Cartan.Defs
import Cartan.Lib.FoldedSharpContinuation

namespace Cartan.Spec

/-- A signed embedded angular graph whose regular physical trace vanishes is round minimal on every patch. Its orbit range is invariant and its reversing coorientation exchanges the two complementary domains. -/
def folded_zero_trace_endpoint_geometry : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → Cartan.SharpContinuation.FineCenters moving dim (fun rows force => let sectionMap := Cartan.Folded.roundSection moving rows; ∀ map height, Cartan.SharpContinuation.Solution dim sectionMap force 1 map height → Cartan.SharpContinuation.ClosedJet param sectionMap height → Cartan.Round.Minimal (dim + 4) (Cartan.Round.inSpace (Set.range map)) ∧ Cartan.invariant (Set.range map) ∧ Cartan.exchangesSides (Set.range map))

end Cartan.Spec
