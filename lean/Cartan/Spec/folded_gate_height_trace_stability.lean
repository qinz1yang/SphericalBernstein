import Cartan.Defs
import Cartan.Lib.FoldedGateHeightLimits

namespace Cartan.Spec

/-- Convergence of the times, height values and chamber two-jets preserves the signed physical meridian trace equation for every unit axis. -/
def folded_gate_height_trace_stability : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ) (rows : Cartan.Folded.BandRows), let param := Cartan.SharpContinuation.parameter dim; let sectionMap := Cartan.Folded.roundSection moving rows; 0 < param → Cartan.Folded.BufferedTube moving param → Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ (force : Cartan.Vec (dim + 6) → ℝ) (times : ℕ → ℝ) (time : ℝ) (heights : ℕ → Cartan.Field ℝ) (height : Cartan.Field ℝ), Continuous force → Filter.Tendsto times Filter.atTop (nhds time) → (∀ index, Cartan.SharpContinuation.ChamberSmooth (heights index)) → Cartan.SharpContinuation.ChamberSmooth height → Cartan.SharpContinuation.ClosedJet param sectionMap height → Cartan.FoldedGateHeightLimits.StripLimit heights height → Cartan.FoldedGateHeightLimits.ChamberTwoJetLimit heights height → (∀ index, Cartan.FoldedGateHeightLimits.PrescribedTrace dim sectionMap force (times index) (heights index)) → Cartan.FoldedGateHeightLimits.PrescribedTrace dim sectionMap force time height

end Cartan.Spec
