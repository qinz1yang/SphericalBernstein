import Cartan.Defs
import Cartan.Lib.FoldedSharpCenterForceCoordinates

namespace Cartan.Spec

/-- At every finite log radius and positive regular label, the oriented weighted physical trace of the fitted center equals the level multiplier times the unstripped compact force. -/
def folded_sharp_center_fitted_unstripping : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → let fitted := Cartan.Folded.roundSection moving (Cartan.Folded.fittedRows moving param); ∀ logq label : ℝ, label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6) → Cartan.FoldedSlabTraceCoordinates.weightedCenter dim param fitted logq label = Cartan.FoldedSharpCenterForceCoordinates.convertedValue moving param logq label

end Cartan.Spec
