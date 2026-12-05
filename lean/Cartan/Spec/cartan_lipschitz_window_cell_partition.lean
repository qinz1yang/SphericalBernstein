import Cartan.Defs
import Cartan.Lib.CylinderNodalTrial

namespace Cartan.Spec

/-- For a Lipschitz test supported radially in the window, its normalized chamber energy is the sum of its physical rectangle energies. -/
def cartan_lipschitz_window_cell_partition : Prop :=
  ∀ (moving : Cartan.MovingData) (param shift upper : ℝ) (test : Cartan.MovingWindowForms.lipschitzTests), 0 ≤ param → Cartan.MovingWindowForms.coefficientControl moving param shift → (∀ radial : ℝ, radial ∉ Set.Icc (Real.log (Cartan.leftCut upper)) (Real.log 16) → ∀ label : ℝ, test.val (radial, label) = 0) → Cartan.MovingWindowForms.lipschitzValue moving param shift test = ∑ cell : Cartan.Cell Cartan.Mesh.cylinder, Cartan.CylinderNodalTrial.rectangleValue moving param shift upper cell test.val

end Cartan.Spec
