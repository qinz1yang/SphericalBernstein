import Cartan.Defs
import Cartan.Lib.FoldedBindingSourceLoad

namespace Cartan.Spec

/-- Cap-preserving six-jet approximation controls the radius-weighted physical center trace uniformly at the same source coordinates, including labels approaching the focal wall. -/
def folded_source_trace_density_row_stability : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ error : ℝ, 0 < error → Cartan.SharpContinuation.FineCenters moving dim (fun rows _ => let actual := Cartan.Folded.roundSection moving rows; let fitted := Cartan.Folded.roundSection moving (Cartan.Folded.fittedRows moving param); ∀ beta label, Cartan.interior beta label → |Cartan.FoldedBindingSourceLoad.density dim actual beta label - Cartan.FoldedBindingSourceLoad.density dim fitted beta label| ≤ error)

end Cartan.Spec
