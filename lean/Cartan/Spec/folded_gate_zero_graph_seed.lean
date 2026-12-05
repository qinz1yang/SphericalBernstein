import Cartan.Defs
import Cartan.Lib.FoldedSharpContinuation

namespace Cartan.Spec

/-- For every sufficiently fine prepared center, its actual embedding and the identically zero angular height solve the prescribed equation at time zero in the closed gate. The range is the full dilated center including both ends. -/
def folded_gate_zero_graph_seed : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → Cartan.SharpContinuation.FineCenters moving dim (fun rows force => let sectionMap := Cartan.Folded.roundSection moving rows; ∃ initial : Cartan.SharpContinuation.SphereMap dim, Cartan.SharpContinuation.Solution dim sectionMap force 0 initial 0 ∧ Cartan.SharpContinuation.ClosedJet param sectionMap 0 ∧ Set.range initial = Cartan.Folded.orbitImage dim (Cartan.Folded.dilatedSection param sectionMap))

end Cartan.Spec
