import Cartan.Defs
import Cartan.Lib.FoldedPrescribedCylinderPullback

namespace Cartan.Spec

/-- The meridian estimates bound the explicit scaled pullback of the force on the whole signed unit tube, including the axial face and angular walls. The pullback is continuously differentiable on the ambient open tube. -/
def folded_prescribed_unit_tube_readout : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ force : Cartan.Vec (dim + 6) → ℝ, Cartan.FoldedCenterPreparation.SignedForce dim force → ∀ axis : Cartan.Vec dim, ‖axis‖ = 1 → ∀ valueBound gradientBound : ℝ, Cartan.FoldedPrescribedCylinderPullback.ChartJetBounds param sectionMap (Cartan.FoldedPrescribedCylinderPullback.sampledForce param sectionMap axis force) valueBound gradientBound → ∀ scale : ℝ, |scale| ≤ 1 → ∀ (height : Cartan.Field ℝ) (graph : Cartan.AngularCylinder.LevelGraph 6), Cartan.FoldedSharpLevelCoordinates.Presentation param sectionMap height graph → let prescribed := Cartan.FoldedPrescribedCylinderPullback.ambientForce axis force scale; ContDiffOn ℝ 1 prescribed graph.tube ∧ ∀ point ∈ graph.tube, ‖point.2‖ = 1 → |prescribed point| ≤ valueBound ∧ Cartan.AngularCylinder.length (Cartan.AngularCylinder.grad prescribed point) ≤ gradientBound

end Cartan.Spec
