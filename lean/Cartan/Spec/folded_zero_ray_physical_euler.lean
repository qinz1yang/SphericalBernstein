import Cartan.Defs
import Cartan.Lib.FoldedSlabTraceCoordinates

namespace Cartan.Spec

/-- For sufficiently fine centers the absolute zero-height Euler trace times the cylinder gradient length equals the absolute weighted physical center trace on the regular chamber. -/
def folded_zero_ray_physical_euler : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → Cartan.SharpContinuation.FineCenters moving dim (fun rows _ => let sectionMap := Cartan.Folded.roundSection moving rows; let points := Cartan.Folded.sectionSlice sectionMap; ∀ (logq label : ℝ), label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6) → |Real.sqrt (1 + (Cartan.measureSlice points param logq label).speed ^ 2) * Cartan.contactTrace points param 0 logq label| = |Cartan.FoldedSlabTraceCoordinates.weightedCenter dim param sectionMap logq label|)

end Cartan.Spec
