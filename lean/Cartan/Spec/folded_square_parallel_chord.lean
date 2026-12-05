import Cartan.Defs
import Cartan.Lib.FoldedSquareTubeStability

namespace Cartan.Spec

/-- Ambient chords in each fitted parallel strip bound the distance between its label-height pairs from below with a uniform positive constant, including at square zero. -/
def folded_square_parallel_chord : Prop :=
  ∀ (data : Cartan.MovingData) (param : ℝ), Cartan.Folded.BufferedTube data param → Cartan.FoldedSquareTube.FittedChart data param → ∃ lower : ℝ, 0 < lower ∧ Cartan.FoldedSquareTube.ChordLower (Cartan.FoldedSquareTube.fittedPoints data param) lower

end Cartan.Spec
