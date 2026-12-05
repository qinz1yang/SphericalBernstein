import Cartan.Defs
import Cartan.Lib.FoldedBufferedTube

namespace Cartan.Spec

/-- Lemma 19 gives a uniform supporting-chord inequality on the whole ordered chamber, the buffered regular sheet, the intrinsic cylinder bounds, the trace conversion for every source jet and the two finite-amplitude barrier comparisons. -/
def cartan_moving_buffered_tube_and_estimates : Prop :=
  ∀ (moving : Cartan.MovingData), Cartan.closedChart moving → Cartan.cylinderGeometry moving → Cartan.endBarriers moving → ∀ param : ℝ, (param ∈ Set.Icc (0 : ℝ) (1/4) ∨ param ∈ ({3/7,1/3,3/11} : Set ℝ)) → Cartan.Folded.BufferedTube moving param ∧ Cartan.Folded.CylinderBounds moving param

end Cartan.Spec
