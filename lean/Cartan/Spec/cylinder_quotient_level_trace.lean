import Cartan.Defs
import Cartan.Lib.LevelCylinderGeometry

namespace Cartan.Spec

/-- On any quotient patch the trace of the second form paired with the product gradient is the negative tangential Hessian trace. The time component of that gradient is the time derivative of the defining function. -/
def cylinder_quotient_level_trace : Prop :=
  ∀ (domain : Set (Cartan.Round.Space 7)) (equation : Cartan.Round.Space 7 → ℝ), IsOpen domain → ContDiffOn ℝ Cartan.Round.smoothOrder equation domain → ∀ point ∈ Cartan.Cylinder.levels domain equation, Cartan.Cylinder.productGradient equation point ≠ 0 → ∀ patch : Cartan.Round.Patch 5 7, Cartan.Round.Patch.At patch (Cartan.Cylinder.levels domain equation) point → Cartan.Round.mean patch.chart patch.base (Cartan.Cylinder.productGradient equation point) = -Cartan.Cylinder.levelTrace equation point ∧ Cartan.Round.axial (Cartan.Cylinder.productGradient equation point) = Cartan.Round.first equation point (Fin.last 6)

end Cartan.Spec
