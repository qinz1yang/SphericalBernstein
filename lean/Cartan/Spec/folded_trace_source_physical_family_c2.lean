import Cartan.Defs
import Cartan.Lib.FoldedSourceTraceExtension

namespace Cartan.Spec

/-- The physically dilated row model is jointly twice continuously differentiable in the row parameter, beta and label at every fitted interior beta, through both ends of the closed half-chamber. -/
def folded_trace_source_physical_family_c2 : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → Cartan.Folded.BufferedTube moving (Cartan.SharpContinuation.parameter dim) → ∀ beta ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), ∀ label ∈ Set.Icc (0 : ℝ) (Real.pi / 6), ContDiffAt ℝ 2 (fun arg : Cartan.FoldedRowBanachParameter.Parameter × ℝ × ℝ => Cartan.FoldedSourceTraceExtension.physicalFamily moving dim arg.1 arg.2.1 arg.2.2) (0, beta, label)

end Cartan.Spec
