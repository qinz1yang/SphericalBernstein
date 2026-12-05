import Cartan.Defs
import Cartan.Lib.AngularProductCylinder

namespace Cartan.Spec

/-- Uniform gradient, Hessian and third derivative tests on unit samples pass to their closure inside a smooth open tube. Project the last two test vectors at each sample before taking the third derivative limit. -/
def angular_cylinder_unit_tensor_bounds_of_closure : Prop :=
  ∀ (size : ℕ) (graph : Cartan.AngularCylinder.LevelGraph size) (samples : Set (Cartan.AngularCylinder.Point size)) (speed curvature thirdSize : ℝ), (∀ point ∈ samples, point ∈ graph.tube ∧ ‖point.2‖ = 1 ∧ Cartan.AngularCylinder.length (Cartan.AngularCylinder.grad graph.distance point) ≤ speed ∧ Cartan.AngularCylinder.hessianBound graph.distance point curvature ∧ Cartan.AngularCylinder.thirdBound graph.distance point thirdSize) → ∀ point ∈ graph.tube, ‖point.2‖ = 1 → point ∈ closure samples → Cartan.AngularCylinder.length (Cartan.AngularCylinder.grad graph.distance point) ≤ speed ∧ Cartan.AngularCylinder.hessianBound graph.distance point curvature ∧ Cartan.AngularCylinder.thirdBound graph.distance point thirdSize

end Cartan.Spec
