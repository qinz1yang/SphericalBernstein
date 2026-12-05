import Cartan.Defs
import Cartan.Lib.FoldedBindingScalarReadout

namespace Cartan.Spec

/-- At vanishing odd heights the signed distance tends to zero and its ambient cylinder gradient approaches the vertical coordinate gradient uniformly. The defining differential is regular there. -/
def folded_binding_distance_vertical_comparison : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → Cartan.Folded.BufferedTube moving (Cartan.SharpContinuation.parameter dim) → Cartan.SharpContinuation.FineCenters moving dim (fun rows _ => ∀ height : Cartan.Field ℝ, (∀ logq label, label ∈ Cartan.SharpContinuation.labels → height logq (-label) = -height logq label) → (∀ eps > (0 : ℝ), ∃ start : ℝ, ∀ logq label, start ≤ logq → label ∈ Set.Icc 0 (Real.pi / 6) → |height logq label| ≤ eps) → ∀ graph : Cartan.AngularCylinder.LevelGraph 6, Cartan.FoldedSharpLevelCoordinates.Presentation (Cartan.SharpContinuation.parameter dim) (Cartan.Folded.roundSection moving rows) height graph → ∀ error > (0 : ℝ), ∃ start : ℝ, ∀ point ∈ graph.carrier, start ≤ |point.1| → Cartan.AngularCylinder.length (Cartan.AngularCylinder.grad graph.defining point) ≠ 0 ∧ |graph.distance point| + Cartan.AngularCylinder.length (Cartan.AngularCylinder.grad graph.distance point - Cartan.AngularCylinder.grad Cartan.FoldedBindingScalarReadout.vertical point) ≤ error)

end Cartan.Spec
