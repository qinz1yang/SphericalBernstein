import Cartan.Defs

namespace Cartan.Spec

/-- Assume branchNorm holds. At each point of ℝ × (0,π/6) and for every jet, the absolute difference between the form evaluations at shifts 1/256 and −1/256 is at most 1536 times the squared jet norm. -/
def cartan_cylinder_shift_energy_difference_bound : Prop :=
  ∀ (moving : Cartan.MovingData) (param : ℝ), Cartan.branchNorm moving param → ∀ (logq label : ℝ), label ∈ Set.Ioo 0 (Real.pi / 6) → ∀ (velocity : Cartan.Coords 2) (value : ℝ), |(Cartan.shiftedForm moving param (1/256) logq label).eval velocity value - (Cartan.shiftedForm moving param (-1/256) logq label).eval velocity value| ≤ 1536 * (velocity 0 ^ 2 + velocity 1 ^ 2 + value ^ 2)

end Cartan.Spec
