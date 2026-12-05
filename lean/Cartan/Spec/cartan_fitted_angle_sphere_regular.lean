import Cartan.Defs
import Cartan.Lib.PhysicalGraphRaySamples

namespace Cartan.Spec

/-- The fitted angle is the restriction of a C4 scalar on the source sphere at every signed, rotated closed sample, including the binding and the walls. -/
def cartan_fitted_angle_sphere_regular : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter), (k = 4 ∨ k = 6) → Cartan.baseBounds k center → ∃ height : Cartan.Sphere (k + 4) → ℝ, ContMDiff (modelWithCornersSelf ℝ (Cartan.Vec (k + 4))) (modelWithCornersSelf ℝ ℝ) 4 height ∧ Cartan.PhysicalGraphRaySamples.AngleSamples center height

end Cartan.Spec
