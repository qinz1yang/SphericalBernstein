import Cartan.Spec.cartan_cylinder_trial_mass_derivative
import Cartan.Lib.CylinderMassTransport

namespace Cartan.Proof

theorem cartan_cylinder_trial_mass_derivative : Cartan.Spec.cartan_cylinder_trial_mass_derivative := by
  intro param ref hparam href radial
  have reverse : CylinderMassTransport.transport ref param radial =
      -CylinderNodalTrial.transport param ref radial := by
    unfold CylinderMassTransport.transport CylinderNodalTrial.transport
    rw [← neg_sub param ref, neg_mul, neg_div, mul_right_comm (2 : ℝ)]
  rw [← reverse, mul_comm (CylinderMassTransport.transport ref param radial)]
  exact CylinderMassTransport.hasDerivAt_scale href hparam radial

end Cartan.Proof
