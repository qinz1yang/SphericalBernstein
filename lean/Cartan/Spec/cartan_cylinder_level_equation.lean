import Cartan.Defs
import Cartan.Lib.LevelCylinderGeometry

namespace Cartan.Spec

/-- In the product cylinder a regular invariant level lifts to a minimal hypersurface exactly when its tangential Hessian trace plus the logarithmic weight drift times its time derivative vanishes. The drift is strictly decreasing and the rescaled coordinate, drift and weight have smooth Gaussian limits on positive radii. -/
def cartan_cylinder_level_equation : Prop :=
  Cartan.Cylinder.GaussianCylinderLimit ∧ ∀ k : ℕ, 2 ≤ k → Cartan.Cylinder.CoordinateGeometry k ∧ Cartan.Cylinder.ScalingLaws k (3 / ((k : ℝ) - 1)) ∧ ∀ (domain : Set (Cartan.Round.Space 7)) (equation : Cartan.Round.Space 7 → ℝ), IsOpen domain → ContDiffOn ℝ Cartan.Round.smoothOrder equation domain → (∀ point ∈ Cartan.Cylinder.levels domain equation, Cartan.Cylinder.productGradient equation point ≠ 0) → Cartan.Round.Regular (k + 4) (Cartan.Cylinder.liftedLevel k domain equation) ∧ (Cartan.Round.Minimal (k + 4) (Cartan.Cylinder.liftedLevel k domain equation) ↔ ∀ point ∈ Cartan.Cylinder.levels domain equation, Cartan.Cylinder.levelTrace equation point + Cartan.Cylinder.drift k (Cartan.Round.axial point) * Cartan.Round.first equation point (Fin.last 6) = 0)

end Cartan.Spec
