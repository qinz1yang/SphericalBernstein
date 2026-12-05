import Cartan.Defs
import Cartan.Lib.CylinderChamberEnergy

namespace Cartan.Spec

/-- Under coefficient control the normalized shifted integral is the diagonal of a bilinear form bounded by a constant times the two weighted jet sizes. -/
def cartan_cylinder_controlled_jet_polarization : Prop :=
  ∀ (moving : Cartan.MovingData) (param shift : ℝ), 0 ≤ param → Cartan.MovingWindowForms.coefficientControl moving param shift → ∃ pairing : LinearMap.BilinForm ℝ Cartan.MovingWindowForms.lipschitzTests, (∀ test, pairing test test = Cartan.MovingWindowForms.lipschitzValue moving param shift test) ∧ ∃ bound : ℝ, 0 ≤ bound ∧ ∀ first second, |pairing first second| ≤ bound * Cartan.CylinderChamberEnergy.jetSize param first * Cartan.CylinderChamberEnergy.jetSize param second

end Cartan.Spec
