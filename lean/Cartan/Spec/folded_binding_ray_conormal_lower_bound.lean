import Cartan.Defs
import Cartan.Lib.BindingSpeedEstimates

namespace Cartan.Spec

/-- On the full closed label interval, the absolute pairing of the physical height column with either signed unit normal is bounded below by a positive constant times the nonaxial radius. -/
def folded_binding_ray_conormal_lower_bound : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → Cartan.BindingSpeedEstimates.CenterControl param sectionMap → ∀ (force : Cartan.Vec (dim + 6) → ℝ) (time : unitInterval) (map : Cartan.SharpContinuation.SphereMap dim) (height : Cartan.Field ℝ), Cartan.SharpContinuation.Solution dim sectionMap force time map height → Cartan.SharpContinuation.ClosedJet param sectionMap height → ∀ (normal : Cartan.Vec (dim + 6) → Cartan.Vec (dim + 6)), Cartan.FoldedGateNormalChart.SignedHypersurface dim (Set.range map) normal → ∀ axis : Cartan.Vec dim, ‖axis‖ = 1 → let point := Cartan.BindingSpeedEstimates.sample axis sectionMap height; (∀ logq label, label ∈ Cartan.SharpContinuation.labels → point logq label ∈ Cartan.Round.inSpace (Set.range map)) → Cartan.BindingSpeedEstimates.LowerPairing (Cartan.FoldedLogMeridianWeights.radius param) (Cartan.BindingSpeedEstimates.pairing (Cartan.BindingSpeedEstimates.angleColumn axis sectionMap height) (fun logq label => normal (point logq label)))

end Cartan.Spec
