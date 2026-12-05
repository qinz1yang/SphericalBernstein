import Cartan.Defs
import Cartan.Lib.FoldedSquareTubeStability

namespace Cartan.Spec

/-- All three fitted parallel gaps dominate a common positive multiple of the corresponding source gap throughout the smaller strip, including the walls and the axial face. -/
def folded_square_parallel_gaps : Prop :=
  ∀ (data : Cartan.MovingData) (param : ℝ), Cartan.Folded.BufferedTube data param → Cartan.FoldedSquareTube.FittedChart data param → ∃ lower : ℝ, 0 < lower ∧ Cartan.FoldedSquareTube.GapLower (Cartan.FoldedSquareTube.fittedPoints data param) lower

end Cartan.Spec
