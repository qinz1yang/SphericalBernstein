import Cartan.Defs
import Cartan.Lib.ReflectedAxialLift

namespace Cartan.Spec

/-- The compact weight has the sharp polynomial majorant at all real scales in the closed unit interval. Its coefficient is strictly less than eight. -/
def compact_weight_sharp_envelope : Prop :=
  ((3 : ℝ) ^ (9 / 2 : ℝ) * Real.exp (-3) < 8) ∧ ∀ d : ℝ, d ∈ Set.Icc 0 1 → ∀ y b : ℝ, y ∈ Set.Icc 0 1 → y ^ 2 + b ^ 2 ≤ 1 → Cartan.Axial.compactWeight d y b ≤ (3 : ℝ) ^ (9 / 2 : ℝ) * Real.exp (-3) * Cartan.Axial.normalLength d b * y ^ 3

end Cartan.Spec
