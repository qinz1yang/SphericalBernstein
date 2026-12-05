import Cartan.Defs
import Cartan.Lib.FoldedGateAxialSpeedSamples

namespace Cartan.Spec

/-- In radius and signed label coordinates the physical graph point and its angular ray velocity are jointly Lipschitz on the axial half-strip. Each sampled graph point belongs to the physical solution image. -/
def folded_axial_graph_ray_lipschitz : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ (force : Cartan.Vec (dim + 6) → ℝ) (time : unitInterval) (map : Cartan.SharpContinuation.SphereMap dim) (height : Cartan.Field ℝ), Cartan.SharpContinuation.Solution dim sectionMap force time map height → Cartan.SharpContinuation.ClosedJet param sectionMap height → ∀ axis : Cartan.Vec dim, ‖axis‖ = 1 → let samples := Cartan.FoldedGateAxialSpeedSamples.rayJet sectionMap height axis; let box := Cartan.FoldedGateAxialSpeedSamples.radiusBox; Set.MapsTo (fun site => (samples site).1) box (Cartan.Round.inSpace (Set.range map)) ∧ ∃ constant : NNReal, LipschitzOnWith constant samples box

end Cartan.Spec
