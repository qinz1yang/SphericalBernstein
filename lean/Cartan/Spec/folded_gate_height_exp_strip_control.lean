import Cartan.Defs
import Cartan.Lib.FoldedGateHeightLimits

namespace Cartan.Spec

/-- On each bounded interval of positive q, the closed slope bound gives a common Lipschitz bound for the heights in q and the closed signed label. The constant stays finite down to q equal to zero. -/
def folded_gate_height_exp_strip_control : Prop :=
  ∀ (moving : Cartan.MovingData) (rows : Cartan.Folded.BandRows) (param : ℝ), 0 < param → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.Folded.BufferedTube moving param → Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ heights : ℕ → Cartan.Field ℝ, (∀ index, Cartan.FoldedGateHeightLimits.SignedContinuous (heights index)) → (∀ index, Cartan.SharpContinuation.ChamberSmooth (heights index)) → (∀ index, Cartan.SharpContinuation.ClosedJet param sectionMap (heights index)) → Cartan.FoldedGateHeightLimits.ExpStripControl heights

end Cartan.Spec
