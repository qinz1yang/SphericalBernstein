import Cartan.Defs
import Cartan.Lib.CylinderNodalTrial

namespace Cartan.Spec

/-- On a single rectangle where a height agrees with the unconjugated nodal interpolant, its physical energy equals the diagonal unadjusted unit-cell bilinear form. -/
def cartan_cylinder_nodal_cell_pullback : Prop :=
  ∀ (moving : Cartan.MovingData) (param ref upper shift : ℝ) (flux : Cartan.Flux), 0 ≤ param → 0 ≤ ref → Cartan.MovingWindowForms.coefficientControl moving param shift → (∀ radial : ℝ, HasDerivAt (Cartan.CylinderNodalTrial.massFactor param ref) (-Cartan.CylinderNodalTrial.transport param ref radial * Cartan.CylinderNodalTrial.massFactor param ref radial) radial) → ∀ (cell : Cartan.Cell Cartan.Mesh.cylinder) (height : ℝ × ℝ → ℝ) (coeff : Cartan.Coords 14280), (∀ time angle : ℝ, Cartan.unitSquare time angle → height (Cartan.CylinderNodalTrial.radialCoord upper cell time, Cartan.CylinderNodalTrial.angularCoord cell angle) = Cartan.CylinderNodalTrial.massFactor param ref (Cartan.CylinderNodalTrial.radialCoord upper cell time) * Cartan.CylinderNodalTrial.interpolant cell coeff time angle) → Cartan.CylinderNodalTrial.rectangleValue moving param shift upper cell height = Cartan.cellBilinear (Cartan.cylinderCellForm moving param ref upper shift flux false cell) cell.weight (Cartan.CylinderNodalTrial.interpolant cell coeff) (Cartan.CylinderNodalTrial.interpolant cell coeff)

end Cartan.Spec
