import Cartan.Spec.cartan_cylinder_nodal_lipschitz_plane
import Cartan.Lib.CylinderNodalAssembly
import Cartan.Lib.CylinderNodalInertia

namespace Cartan.Proof

theorem cartan_cylinder_nodal_lipschitz_plane : Cartan.Spec.cartan_cylinder_nodal_lipschitz_plane := by
  intro moving param ref upper flux hparam href hcontrol certificate
  exact CylinderNodalInertia.map_plane (CylinderNodalTests.trialMap hparam href upper)
    (CylinderNodalAssembly.lipschitzValue_zero moving param (1 / 256))
    (fun coeff => (CylinderNodalAssembly.trial_value moving hparam href upper (1 / 256) flux hcontrol coeff).le)
    (CylinderNodalInertia.plane_of_lowerInertia certificate)

end Cartan.Proof
