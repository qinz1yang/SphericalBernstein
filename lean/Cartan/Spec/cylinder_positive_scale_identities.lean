import Cartan.Defs
import Cartan.Lib.LevelCylinderGeometry

namespace Cartan.Spec

/-- At physical scale the drift is strictly decreasing, the weight and radius have the stated derivatives, and the rescaled time, drift and weight agree with their hyperbolic expressions. -/
def cylinder_positive_scale_identities : Prop :=
  ∀ k : ℕ, 2 ≤ k → Cartan.Cylinder.ScalingLaws k (3 / ((k : ℝ) - 1))

end Cartan.Spec
