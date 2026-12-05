import Cartan.Defs
import Cartan.Lib.CellSchurMoments

namespace Cartan.Spec

/-- The uniform or focal product probability on a cylinder cell bounds the variance of a differentiable height with continuous first derivatives by the certified multiple of its principal gradient energy. -/
def cartan_cylinder_cell_dual_variance : Prop :=
  ∀ (cell : Cartan.Cell Cartan.Mesh.cylinder) (field : Cartan.Field Cartan.Form) (bounds : Cartan.LocalBounds) (height : Cartan.Field ℝ), Cartan.CellSchurMoments.regularCoefficients field → Cartan.LocalBounds.valid bounds cell field → ContDiff ℝ 1 (Function.uncurry height) → Cartan.Cell.average cell (fun time angle => (height time angle - Cartan.Cell.average cell height) ^ 2) ≤ bounds.variance * Cartan.CellSchurMoments.gradientEnergy cell field height

end Cartan.Spec
