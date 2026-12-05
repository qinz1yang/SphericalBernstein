import Cartan.Defs
import Cartan.Lib.CylinderChamberEnergy

namespace Cartan.Spec

/-- The weighted L² size of the value and the two physical derivatives is a seminorm on compact Lipschitz seam-zero tests for each nonnegative parameter. -/
def cartan_cylinder_chamber_jet_seminorm : Prop :=
  ∀ (param : ℝ), 0 ≤ param → ∃ size : Seminorm ℝ Cartan.MovingWindowForms.lipschitzTests, ∀ test, size test = Cartan.CylinderChamberEnergy.jetSize param test

end Cartan.Spec
