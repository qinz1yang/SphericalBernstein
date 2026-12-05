import Cartan.Defs
import Cartan.Lib.FoldedPrescribedCylinderPullback

namespace Cartan.Spec

/-- On the fitted regular half tube the frozen prescription has a uniform positive margin in both its value and its product gradient. Reserve two equal portions of that margin at every real log radius. -/
def folded_prescribed_fitted_tube_jet_margin : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.compactForceBounds moving param → Cartan.Folded.BufferedTube moving param → Cartan.Folded.CylinderBounds moving param → let fitted := Cartan.Folded.roundSection moving (Cartan.Folded.fittedRows moving param); ∃ loss : ℝ, 0 < loss ∧ Cartan.FoldedPrescribedCylinderPullback.ChartJetBounds param fitted (Cartan.FoldedSlabPrescribedForce.frozenForce dim fitted) (1 / 2 ^ 30 - loss - loss) (1 / 128 - loss - loss)

end Cartan.Spec
