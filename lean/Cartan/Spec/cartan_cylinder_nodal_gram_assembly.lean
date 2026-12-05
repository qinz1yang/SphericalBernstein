import Cartan.Defs
import Cartan.Lib.CylinderNodalTrial

namespace Cartan.Spec

/-- Expanding the unit-cell interpolants in the hat basis gives the negative of the frozen nodal matrix quadratic. Coefficient control justifies finite linearity of the integrals at the focal column as well. -/
def cartan_cylinder_nodal_gram_assembly : Prop :=
  ∀ (moving : Cartan.MovingData) (param ref upper shift : ℝ) (flux : Cartan.Flux), 0 ≤ param → 0 ≤ ref → Cartan.MovingWindowForms.coefficientControl moving param shift → ∀ coeff : Cartan.Coords 14280, (∑ cell : Cartan.Cell Cartan.Mesh.cylinder, Cartan.cellBilinear (Cartan.cylinderCellForm moving param ref upper shift flux false cell) cell.weight (Cartan.CylinderNodalTrial.interpolant cell coeff) (Cartan.CylinderNodalTrial.interpolant cell coeff)) = -Cartan.Spectral.matrixValue (Cartan.nodalTrial (Cartan.cylinderCellForm moving param ref upper shift flux false)) coeff

end Cartan.Spec
