import Cartan.Defs
import Cartan.Lib.PhysicalGraphRaySamples

namespace Cartan.Spec

/-- The squared-angle certificate on the positive open chamber bounds every closed sample of a continuous fitted height by 17/1000 in absolute value, strictly inside the base tube. -/
def cartan_fitted_angle_uniform_tube_bound : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (height : Cartan.Sphere (k + 4) → ℝ), (k = 4 ∨ k = 6) → Cartan.physicalBounds k center → Continuous height → Cartan.PhysicalGraphRaySamples.AngleSamples center height → ∀ foot, |height foot| ≤ 17 / 1000 ∧ |height foot| < Real.arctan (1 / 49)

end Cartan.Spec
