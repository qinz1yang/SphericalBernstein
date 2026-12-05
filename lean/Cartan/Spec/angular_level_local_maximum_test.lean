import Cartan.Defs
import Cartan.Lib.SignedStripBarrierCalculus

namespace Cartan.Spec

/-- At a relative local maximum on the full regular cylinder level, the projected gradient vanishes and the drifted level Laplacian of a twice continuously differentiable field is nonpositive. -/
def angular_level_local_maximum_test : Prop :=
  ∀ (size : ℕ), 2 ≤ size → ∀ (graph : Cartan.AngularCylinder.LevelGraph size) (field : Cartan.AngularCylinder.Point size → ℝ) (drift : ℝ → ℝ) (point : Cartan.AngularCylinder.Point size), point ∈ graph.carrier → graph.positivePairing point → ContDiffAt ℝ 2 field point → IsLocalMaxOn field graph.carrier point → Cartan.AngularCylinder.levelProjection graph.defining point (Cartan.AngularCylinder.grad field point) = 0 ∧ Cartan.AngularCylinder.levelDriftOperator drift graph.defining field point ≤ 0

end Cartan.Spec
