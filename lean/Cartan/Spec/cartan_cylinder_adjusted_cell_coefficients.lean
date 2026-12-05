import Cartan.Defs
import Cartan.Lib.MovingWindowForms
import Cartan.Lib.CellSchurMoments

namespace Cartan.Spec

/-- Each coefficient of the adjusted cylinder form is continuous and bounded on the open unit cell, including in the focal column. -/
def cartan_cylinder_adjusted_cell_coefficients : Prop :=
  ∀ (moving : Cartan.MovingData) (param ref upper : ℝ) (flux : Cartan.Flux), 0 ≤ param → 0 ≤ ref → Cartan.MovingWindowForms.coefficientControl moving param (-1/256) → ∀ cell : Cartan.Cell Cartan.Mesh.cylinder, Cartan.CellSchurMoments.regularCoefficients (Cartan.cylinderCellForm moving param ref upper (-1/256) flux true cell)

end Cartan.Spec
