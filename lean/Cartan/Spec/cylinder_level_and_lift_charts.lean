import Cartan.Defs
import Cartan.Lib.LevelCylinderGeometry

namespace Cartan.Spec

/-- The nonzero product gradient gives five-dimensional embedded patches on the quotient level. Their products with angular fiber patches give embedded patches of dimension k + 4 on the lift. -/
def cylinder_level_and_lift_charts : Prop :=
  ∀ k : ℕ, 2 ≤ k → Cartan.Cylinder.CoordinateGeometry k → ∀ (domain : Set (Cartan.Round.Space 7)) (equation : Cartan.Round.Space 7 → ℝ), IsOpen domain → ContDiffOn ℝ Cartan.Round.smoothOrder equation domain → (∀ point ∈ Cartan.Cylinder.levels domain equation, Cartan.Cylinder.productGradient equation point ≠ 0) → Cartan.Round.Regular 5 (Cartan.Cylinder.levels domain equation) ∧ Cartan.Round.Regular (k + 4) (Cartan.Cylinder.liftedLevel k domain equation)

end Cartan.Spec
