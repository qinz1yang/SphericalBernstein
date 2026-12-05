import Cartan.Defs
import Cartan.Lib.SignedStripBarrierCalculus

namespace Cartan.Spec

/-- For a signed quadratic test with zero projected gradient and nonpositive drifted level Laplacian, the tangent projection and parallel trace identities bound its scale by the available traces with the adjustable strip response. -/
def angular_quadratic_contact_trace_bound : Prop :=
  ∀ (size : ℕ), 2 ≤ size → ∀ (graph : Cartan.AngularCylinder.LevelGraph size) (point : Cartan.AngularCylinder.Point size) (drift : ℝ → ℝ) (speed curvature force center width sign scale : ℝ), point ∈ graph.carrier → graph.positivePairing point → graph.slope point ≤ 1 / 16 → Cartan.AngularCylinder.length (Cartan.AngularCylinder.grad graph.distance point) ≤ speed → Cartan.AngularCylinder.hessianBound graph.distance point curvature → |Cartan.AngularCylinder.weightedMean drift graph.defining point| ≤ force → |drift point.1| ≤ 22 → 1 ≤ speed → 0 ≤ curvature → force ∈ Set.Icc 0 1 → |point.1 - center| ≤ width → |sign| = 1 → 0 < scale → Cartan.AngularCylinder.levelProjection graph.defining point (Cartan.AngularCylinder.grad (Cartan.AngularCylinder.stripQuadraticTest graph.distance center sign scale) point) = 0 → Cartan.AngularCylinder.levelDriftOperator drift graph.defining (Cartan.AngularCylinder.stripQuadraticTest graph.distance center sign scale) point ≤ 0 → Cartan.AngularCylinder.stripResponse speed curvature width * scale ≤ |Cartan.AngularCylinder.parallelTrace drift graph.distance point| + speed * force

end Cartan.Spec
