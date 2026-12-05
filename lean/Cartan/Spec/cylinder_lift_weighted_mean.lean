import Cartan.Defs
import Cartan.Lib.LevelCylinderGeometry

namespace Cartan.Spec

/-- Given regular quotient and lifted patches, the lift is minimal exactly when the quotient mean paired with the product gradient equals the drift times its time component on every quotient patch. -/
def cylinder_lift_weighted_mean : Prop :=
  ∀ k : ℕ, 2 ≤ k → Cartan.Cylinder.CoordinateGeometry k → ∀ (domain : Set (Cartan.Round.Space 7)) (equation : Cartan.Round.Space 7 → ℝ), IsOpen domain → ContDiffOn ℝ Cartan.Round.smoothOrder equation domain → (∀ point ∈ Cartan.Cylinder.levels domain equation, Cartan.Cylinder.productGradient equation point ≠ 0) → Cartan.Round.Regular 5 (Cartan.Cylinder.levels domain equation) → Cartan.Round.Regular (k + 4) (Cartan.Cylinder.liftedLevel k domain equation) → (Cartan.Round.Minimal (k + 4) (Cartan.Cylinder.liftedLevel k domain equation) ↔ ∀ point ∈ Cartan.Cylinder.levels domain equation, ∀ patch : Cartan.Round.Patch 5 7, Cartan.Round.Patch.At patch (Cartan.Cylinder.levels domain equation) point → Cartan.Round.mean patch.chart patch.base (Cartan.Cylinder.productGradient equation point) = Cartan.Cylinder.drift k (Cartan.Round.axial point) * Cartan.Round.axial (Cartan.Cylinder.productGradient equation point))

end Cartan.Spec
