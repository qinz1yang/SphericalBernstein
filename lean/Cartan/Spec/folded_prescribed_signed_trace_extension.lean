import Cartan.Defs
import Cartan.Lib.FoldedPrescribedCylinderPullback

namespace Cartan.Spec

/-- For a continuous odd height in the band, propagate a signed equation from the positive regular meridian to the entire carrier at nonzero time by isometries and continuity. The prescribed field keeps its given scale on both time sheets. -/
def folded_prescribed_signed_trace_extension : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ force : Cartan.Vec (dim + 6) → ℝ, Cartan.FoldedCenterPreparation.SignedForce dim force → ∀ (axis : Cartan.Vec dim), ‖axis‖ = 1 → ∀ (scale : ℝ) (height : Cartan.Field ℝ), ContinuousOn (Function.uncurry height) (Set.univ ×ˢ Cartan.SharpContinuation.labels) → (∀ logq label, label ∈ Cartan.SharpContinuation.labels → height logq (-label) = -height logq label) → (∀ logq label, label ∈ Cartan.SharpContinuation.labels → |height logq label| ≤ 1 / 2 ^ 23) → ∀ graph : Cartan.AngularCylinder.LevelGraph 6, Cartan.FoldedSharpLevelCoordinates.Presentation param sectionMap height graph → let prescribed := Cartan.FoldedPrescribedCylinderPullback.ambientForce axis force scale; Cartan.FoldedPrescribedCylinderPullback.RegularEquation param sectionMap height graph prescribed → ∀ point ∈ graph.carrier, point.1 ≠ 0 → Cartan.AngularCylinder.weightedMean (Cartan.AngularCylinder.radialDrift param) graph.defining point = prescribed point

end Cartan.Spec
