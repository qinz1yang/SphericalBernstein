import Cartan.Defs
import Cartan.Lib.FoldedSlabRay

namespace Cartan.Spec

/-- On a level carrier, a bound below one on the gradient of distance minus defining ensures a positive oriented normal pairing and bounds the projected distance gradient by the same number. -/
def angular_level_projection_of_gradient_difference : Prop :=
  ∀ (size : ℕ) (graph : Cartan.AngularCylinder.LevelGraph size) (point : Cartan.AngularCylinder.Point size) (bound : ℝ), point ∈ graph.carrier → bound < 1 → Cartan.AngularCylinder.length (Cartan.FoldedSlabRay.heightGradient graph point) ≤ bound → graph.positivePairing point ∧ graph.slope point ≤ bound

end Cartan.Spec
