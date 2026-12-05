import Cartan.Defs
import Cartan.Lib.FoldedSourceTraceExtension

namespace Cartan.Spec

/-- The fitted physical axial coordinate is nonzero and the physical position and its two source derivatives are linearly independent, including on the focal wall. -/
def folded_trace_source_fitted_frame_rank : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → Cartan.Folded.BufferedTube moving (Cartan.SharpContinuation.parameter dim) → ∀ beta ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), ∀ label ∈ Set.Icc (0 : ℝ) (Real.pi / 6), let points := Cartan.FoldedSourceTraceExtension.physicalFamily moving dim 0; points beta label 2 ≠ 0 ∧ LinearIndependent ℝ (Cartan.FoldedSourceTraceExtension.columns points beta label)

end Cartan.Spec
