import Cartan.Defs
import Cartan.Lib.FoldedSourceForceTrace
import Cartan.Lib.FoldedBufferedTube

namespace Cartan.Spec

/-- On the real fitted unit link the geometric compact force is the stripped cofactor trace multiplied by the positive odd factor in the open half chamber. -/
def folded_compact_force_stripped_cofactor : Prop :=
  ∀ (moving : Cartan.MovingData) (param : ℝ), 0 < param → Cartan.Folded.BufferedTube moving param → ∀ beta label : ℝ, Cartan.interior beta label → let radial := (Real.sin beta) ^ 2; let angular := (Real.sin (3 * label)) ^ 2; Cartan.FoldedSourceForceTrace.compactForce param (Cartan.compactPoint moving param) beta label = Real.sqrt (radial * angular) * Cartan.strippedTrace moving param radial angular

end Cartan.Spec
