import Cartan.Defs
import Cartan.Lib.CylinderNodalTrial

namespace Cartan.Spec

/-- The derivative of the square root of reference mass divided by physical mass is minus the transport coefficient times that square root. The identity includes zero for either parameter. -/
def cartan_cylinder_trial_mass_derivative : Prop :=
  ∀ (param ref : ℝ), 0 ≤ param → 0 ≤ ref → ∀ radial : ℝ, HasDerivAt (Cartan.CylinderNodalTrial.massFactor param ref) (-Cartan.CylinderNodalTrial.transport param ref radial * Cartan.CylinderNodalTrial.massFactor param ref radial) radial

end Cartan.Spec
