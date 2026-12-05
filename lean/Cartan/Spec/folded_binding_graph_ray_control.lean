import Cartan.Defs
import Cartan.Lib.BindingSpeedEstimates

namespace Cartan.Spec

/-- For a fixed unit axis the sample belongs to the physical surface and is within a constant times the nonaxial radius of the binding pole. The sample and its height column have coordinate derivatives of order at most that radius, and the column has norm at most one. -/
def folded_binding_graph_ray_control : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → Cartan.BindingSpeedEstimates.CenterControl param sectionMap → ∀ (force : Cartan.Vec (dim + 6) → ℝ) (time : unitInterval) (map : Cartan.SharpContinuation.SphereMap dim) (height : Cartan.Field ℝ), Cartan.SharpContinuation.Solution dim sectionMap force time map height → Cartan.SharpContinuation.ClosedJet param sectionMap height → ∀ axis : Cartan.Vec dim, ‖axis‖ = 1 → Cartan.BindingSpeedEstimates.RayControl (Cartan.FoldedLogMeridianWeights.radius param) (Cartan.Round.inSpace (Set.range map)) (Cartan.BindingSolutionNormalSecants.pole axis) (Cartan.BindingSpeedEstimates.sample axis sectionMap height) (Cartan.BindingSpeedEstimates.angleColumn axis sectionMap height)

end Cartan.Spec
