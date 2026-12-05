import Cartan.Defs

namespace Cartan.Spec

/-- For every nonnegative parameter satisfying branchNorm, at every point of ℝ × (0,π/6) the absolute value of the unamplified form at shift −1/256 on any jet is at most 12288 times its squared jet norm. -/
def cartan_cylinder_minus_unamplified_bound : Prop :=
  ∀ (moving : Cartan.MovingData) (param : ℝ), 0 ≤ param → Cartan.branchNorm moving param → ∀ (logq label : ℝ), label ∈ Set.Ioo 0 (Real.pi / 6) → ∀ (velocity : Cartan.Coords 2) (value : ℝ), |(Cartan.shiftedForm moving param (-1/256) logq label).eval velocity value| ≤ 12288 * (velocity 0 ^ 2 + velocity 1 ^ 2 + value ^ 2)

end Cartan.Spec
