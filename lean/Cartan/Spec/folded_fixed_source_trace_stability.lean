import Cartan.Defs
import Cartan.Lib.FoldedSourceForceTrace
import Cartan.Lib.FoldedCenterPreparation
import Cartan.Lib.FoldedSharpContinuation

namespace Cartan.Spec

/-- Radius-weighted physical traces of cap-preserving smoothings converge uniformly to the fitted trace when evaluated at identical source coordinates. The estimate includes regular points arbitrarily close to the collapsed orbits. -/
def folded_fixed_source_trace_stability : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ error : ℝ, 0 < error → ∃ cutoff : ℝ, 0 < cutoff ∧ ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → Cartan.FoldedCenterPreparation.SixJetClose (Cartan.Folded.fittedRows moving param) rows cutoff → ∀ beta label : ℝ, Cartan.interior beta label → |Cartan.FoldedSourceForceTrace.radiusTrace dim param (Cartan.Folded.roundSection moving rows) beta label - Cartan.FoldedSourceForceTrace.radiusTrace dim param (Cartan.compactPoint moving param) beta label| ≤ error

end Cartan.Spec
