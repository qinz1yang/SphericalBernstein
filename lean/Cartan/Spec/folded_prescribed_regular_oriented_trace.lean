import Cartan.Defs
import Cartan.Lib.FoldedPrescribedCylinderPullback

namespace Cartan.Spec

/-- One orientation sign converts the physical solution equation into the weighted cylinder equation on all unrotated positive regular graph samples. The sign comes from the transverse normals and applies through zeros of the prescribed force. -/
def folded_prescribed_regular_oriented_trace : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ (force : Cartan.Vec (dim + 6) → ℝ) (time : ℝ) (map : Cartan.SharpContinuation.SphereMap dim) (height : Cartan.Field ℝ), Cartan.SharpContinuation.Solution dim sectionMap force time map height → Cartan.SharpContinuation.ClosedJet param sectionMap height → ∀ graph : Cartan.AngularCylinder.LevelGraph 6, Cartan.FoldedSharpLevelCoordinates.Presentation param sectionMap height graph → ∀ axis : Cartan.Vec dim, ‖axis‖ = 1 → ∃ orientation : ℝ, |orientation| = 1 ∧ Cartan.FoldedPrescribedCylinderPullback.RegularEquation param sectionMap height graph (Cartan.FoldedPrescribedCylinderPullback.ambientForce axis force (orientation * (1 - time)))

end Cartan.Spec
