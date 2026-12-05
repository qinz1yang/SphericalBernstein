import Cartan.Defs
import Cartan.Lib.FoldedSourceTraceExtension

namespace Cartan.Spec

/-- Wall reflection makes the merging gap vanish for both the physical position and its oriented cofactor normal wherever the source map is differentiable at the wall. -/
def folded_trace_source_cofactor_wall : Prop :=
  ∀ (moving : Cartan.MovingData) (param : ℝ) (rows : Cartan.Folded.BandRows) (beta : ℝ), let points := Cartan.Folded.dilatedSection param (Cartan.Folded.roundSection moving rows); DifferentiableAt ℝ (Function.uncurry points) (beta, Cartan.FoldedMeridianWall.wallAngle) → Cartan.FoldedSourceTraceExtension.WallZeros points beta

end Cartan.Spec
