import Cartan.Defs
import Cartan.Lib.AngularProductCylinder

namespace Cartan.Spec

/-- Suppose a model field and a representative agree on the carrier at absolute cylinder times strictly larger than a cutoff. At each regular carrier point in this tail where both fields are differentiable, the intrinsic slope is at most the length of the difference between the distance and model gradients plus the length of the representative gradient, in the product metric. -/
def angular_binding_projection_tail_estimate : Prop :=
  ∀ (size : ℕ) (graph : Cartan.AngularCylinder.LevelGraph size) (model field : Cartan.AngularCylinder.Point size → ℝ) (start : ℝ), (∀ other ∈ graph.carrier, start < |other.1| → field other = model other) → ∀ point ∈ graph.carrier, start < |point.1| → Cartan.AngularCylinder.length (Cartan.AngularCylinder.grad graph.defining point) ≠ 0 → DifferentiableAt ℝ model point → DifferentiableAt ℝ field point → graph.slope point ≤ Cartan.AngularCylinder.length (Cartan.AngularCylinder.grad graph.distance point - Cartan.AngularCylinder.grad model point) + Cartan.AngularCylinder.length (Cartan.AngularCylinder.grad field point)

end Cartan.Spec
