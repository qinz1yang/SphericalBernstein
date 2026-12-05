import Cartan.Defs
import Cartan.Spec.angular_slope_contact_normal_variation

namespace Cartan.Spec

/-- At the same contact point, bound the difference between graph-normal and parallel-normal variations by the quadratic slope and height terms. -/
def angular_slope_contact_parallel_normal_derivative_difference_bound : Prop :=
  ∀ (size : ℕ) (graph : Cartan.AngularCylinder.LevelGraph size) (point : Cartan.AngularCylinder.Point size) (scale curvature : ℝ), point ∈ Cartan.AngularCylinder.LevelGraph.carrier graph → Cartan.AngularCylinder.LevelGraph.positivePairing graph point → Cartan.AngularCylinder.LevelGraph.slope graph point ≤ 1 / 4 → Cartan.AngularCylinder.hessianBound (Cartan.AngularCylinder.LevelGraph.distance graph) point curvature → scale ^ 2 * |Cartan.AngularCylinder.LevelGraph.distance graph point| ≤ curvature → IsMaxOn (Cartan.AngularCylinder.LevelGraph.slopeEnergy graph scale) (Cartan.AngularCylinder.LevelGraph.carrier graph) point → Cartan.AngularCylinder.length (Cartan.AngularCylinder.normalVariation (Cartan.AngularCylinder.LevelGraph.defining graph) point (Cartan.AngularCylinder.LevelGraph.surfaceGrad graph (Cartan.AngularCylinder.LevelGraph.distance graph) point) - Cartan.AngularCylinder.normalVariation (Cartan.AngularCylinder.LevelGraph.distance graph) point (Cartan.AngularCylinder.LevelGraph.surfaceGrad graph (Cartan.AngularCylinder.LevelGraph.distance graph) point)) ≤ 2 * curvature * (Cartan.AngularCylinder.LevelGraph.slope graph point) ^ 2 + 2 * scale ^ 2 * |Cartan.AngularCylinder.LevelGraph.distance graph point| * Cartan.AngularCylinder.LevelGraph.slope graph point

end Cartan.Spec
