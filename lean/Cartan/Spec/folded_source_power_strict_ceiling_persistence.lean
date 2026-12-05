import Cartan.Defs
import Cartan.Lib.FoldedCenterTraceMass

namespace Cartan.Spec

/-- Every finite strict upper bound for the fitted source power also bounds the source power of all sufficiently fine prepared centers. -/
def folded_source_power_strict_ceiling_persistence : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ ceiling : ℝ, Cartan.FoldedCenterTraceMass.sourcePower dim (Cartan.Folded.roundSection moving (Cartan.Folded.fittedRows moving param)) < ENNReal.ofReal ceiling → Cartan.SharpContinuation.FineCenters moving dim (fun rows _ => Cartan.FoldedCenterTraceMass.sourcePower dim (Cartan.Folded.roundSection moving rows) ≤ ENNReal.ofReal ceiling)

end Cartan.Spec
