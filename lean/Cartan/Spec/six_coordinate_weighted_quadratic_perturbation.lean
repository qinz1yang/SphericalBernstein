import Cartan.Defs

namespace Cartan.Spec

/-- A fitted lower bound in a diagonally weighted sum of squares and small weighted coefficient errors for the metric and a test form imply the requested test-form error relative to the prepared metric. The coefficient tolerance depends only on the lower bound and relative error. -/
def six_coordinate_weighted_quadratic_perturbation : Prop :=
  ∀ lower error : ℝ, 0 < lower → 0 < error → ∃ tolerance : ℝ, 0 < tolerance ∧ ∀ (scale : Cartan.Coords 6) (fitted prepared before after : Cartan.SqMat 6), (∀ weights : Cartan.Coords 6, lower * (∑ index, (scale index * weights index) ^ 2) ≤ Cartan.quadratic fitted weights) → (∀ row col : Fin 6, |fitted row col - prepared row col| ≤ tolerance * |scale row * scale col|) → (∀ row col : Fin 6, |before row col - after row col| ≤ tolerance * |scale row * scale col|) → ∀ weights : Cartan.Coords 6, |Cartan.quadratic before weights - Cartan.quadratic after weights| ≤ error * Cartan.quadratic prepared weights

end Cartan.Spec
