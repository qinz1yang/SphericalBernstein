import Cartan.Defs
import Cartan.Lib.AngularSlopeBochner

namespace Cartan.Spec

/-- At a maximum of the penalized energy, bound the covariant derivative of the graph normal along the distance gradient and its difference from the derivative of the parallel normal. -/
def angular_slope_contact_normal_variation : Prop :=
  ∀ (size : ℕ) (graph : Cartan.AngularCylinder.LevelGraph size) (point : Cartan.AngularCylinder.Point size) (scale curvature : ℝ), point ∈ graph.carrier → graph.positivePairing point → graph.slope point ≤ 1 / 4 → Cartan.AngularCylinder.hessianBound graph.distance point curvature → scale ^ 2 * |graph.distance point| ≤ curvature → IsMaxOn (graph.slopeEnergy scale) graph.carrier point → let direction := graph.surfaceGrad graph.distance point; let normalChange := Cartan.AngularCylinder.normalVariation graph.defining point direction; let parallelChange := Cartan.AngularCylinder.normalVariation graph.distance point direction; Cartan.AngularCylinder.length normalChange ≤ 3 * curvature * graph.slope point ∧ Cartan.AngularCylinder.length (normalChange - parallelChange) ≤ 2 * curvature * graph.slope point ^ 2 + 2 * scale ^ 2 * |graph.distance point| * graph.slope point

end Cartan.Spec
