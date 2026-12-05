import Cartan.Defs
import Cartan.Lib.FoldedSourceTraceExtension

namespace Cartan.Spec

/-- The first two fitted physical gaps stay nonzero on the closed half-chamber. The third has a simple zero at the focal wall, so its divided value, including its label derivative at the wall, stays nonzero. -/
def folded_trace_source_fitted_divided_gaps : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → Cartan.Folded.BufferedTube moving (Cartan.SharpContinuation.parameter dim) → ∀ beta ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), ∀ label ∈ Set.Icc (0 : ℝ) (Real.pi / 6), ∀ index : Fin 3, Cartan.FoldedSourceTraceExtension.dividedGap (Cartan.FoldedSourceTraceExtension.physicalFamily moving dim 0) beta label index ≠ 0

end Cartan.Spec
