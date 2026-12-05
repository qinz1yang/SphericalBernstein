import Cartan.Defs
import Cartan.Lib.FoldedPrescribedCylinderPullback

namespace Cartan.Spec

/-- On a prepared regular tube, dividing the preparation's volume error by the parallel Jacobian changes the frozen estimate into the sampled physical-force estimate. Its cost in value and first derivative can be made arbitrarily small, uniformly in the unit axial direction. -/
def folded_prescribed_volume_tube_jet_correction : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → Cartan.Folded.CylinderBounds moving param → ∀ loss : ℝ, 0 < loss → Cartan.SharpContinuation.FineCenters moving dim (fun rows force => let sectionMap := Cartan.Folded.roundSection moving rows; ∀ valueBound gradientBound : ℝ, Cartan.FoldedPrescribedCylinderPullback.ChartJetBounds param sectionMap (Cartan.FoldedSlabPrescribedForce.frozenForce dim sectionMap) valueBound gradientBound → ∀ axis : Cartan.Vec dim, ‖axis‖ = 1 → Cartan.FoldedPrescribedCylinderPullback.ChartJetBounds param sectionMap (Cartan.FoldedPrescribedCylinderPullback.sampledForce param sectionMap axis force) (valueBound + loss) (gradientBound + loss))

end Cartan.Spec
