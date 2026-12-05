import Cartan.Defs
import Cartan.Lib.FoldedSharpLevelCoordinates

namespace Cartan.Spec

/-- Convert the prescribed physical equation to a weighted cylinder equation with an ambient scalar of magnitude at most two to the minus thirtieth power and product gradient at most one over 128. -/
def folded_sharp_prescribed_trace_bounds : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.compactForceBounds moving param → Cartan.Folded.BufferedTube moving param → Cartan.Folded.CylinderBounds moving param → Cartan.SharpContinuation.FineCenters moving dim (fun rows force => let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.SharpContinuation.SmallVolumeDerivative dim sectionMap force → Cartan.SharpContinuation.OnClosedGate dim sectionMap force (fun height => ∀ graph : Cartan.AngularCylinder.LevelGraph 6, Cartan.FoldedSharpLevelCoordinates.Presentation param sectionMap height graph → ∃ prescribed : Cartan.AngularCylinder.Point 6 → ℝ, ContDiffOn ℝ 1 prescribed graph.tube ∧ (∀ point ∈ graph.tube, ‖point.2‖ = 1 → |prescribed point| ≤ 1 / 2 ^ 30 ∧ Cartan.AngularCylinder.length (Cartan.AngularCylinder.grad prescribed point) ≤ 1 / 128) ∧ ∀ point ∈ graph.carrier, point.1 ≠ 0 → Cartan.AngularCylinder.weightedMean (Cartan.AngularCylinder.radialDrift param) graph.defining point = prescribed point))

end Cartan.Spec
