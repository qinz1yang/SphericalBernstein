import Cartan.Defs
import Cartan.Lib.FoldedPrescribedCylinderPullback

namespace Cartan.Spec

/-- A fitted frozen first-jet estimate transfers to the frozen trace of every sufficiently close prepared section, with arbitrarily small additive loss. Each gradient is measured in its own tube metric. -/
def folded_prescribed_frozen_tube_jet_stability : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → Cartan.Folded.CylinderBounds moving param → let fitted := Cartan.Folded.roundSection moving (Cartan.Folded.fittedRows moving param); ∀ loss : ℝ, 0 < loss → ∀ valueBound gradientBound : ℝ, Cartan.FoldedPrescribedCylinderPullback.ChartJetBounds param fitted (Cartan.FoldedSlabPrescribedForce.frozenForce dim fitted) valueBound gradientBound → Cartan.SharpContinuation.FineCenters moving dim (fun rows _ => let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedPrescribedCylinderPullback.ChartJetBounds param sectionMap (Cartan.FoldedSlabPrescribedForce.frozenForce dim sectionMap) (valueBound + loss) (gradientBound + loss))

end Cartan.Spec
