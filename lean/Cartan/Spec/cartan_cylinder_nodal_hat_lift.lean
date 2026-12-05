import Cartan.Defs
import Cartan.Lib.CylinderNodalTrial

namespace Cartan.Spec

/-- The nodal coefficients lift linearly to compact Lipschitz seam-zero tests. The lift vanishes in the radial tails and agrees on each open rectangle with the local hat sum times the inverse conjugating factor. -/
def cartan_cylinder_nodal_hat_lift : Prop :=
  ∀ (param ref upper : ℝ), 0 ≤ param → 0 ≤ ref → (∀ radial : ℝ, HasDerivAt (Cartan.CylinderNodalTrial.massFactor param ref) (-Cartan.CylinderNodalTrial.transport param ref radial * Cartan.CylinderNodalTrial.massFactor param ref radial) radial) → ∃ lift : Cartan.Coords 14280 →ₗ[ℝ] Cartan.MovingWindowForms.lipschitzTests, ∀ coeff, (∀ radial : ℝ, radial ∉ Set.Icc (Real.log (Cartan.leftCut upper)) (Real.log 16) → ∀ label : ℝ, (lift coeff).val (radial, label) = 0) ∧ ∀ (cell : Cartan.Cell Cartan.Mesh.cylinder) (time angle : ℝ), Cartan.unitSquare time angle → (lift coeff).val (Cartan.CylinderNodalTrial.radialCoord upper cell time, Cartan.CylinderNodalTrial.angularCoord cell angle) = Cartan.CylinderNodalTrial.massFactor param ref (Cartan.CylinderNodalTrial.radialCoord upper cell time) * Cartan.CylinderNodalTrial.interpolant cell coeff time angle

end Cartan.Spec
