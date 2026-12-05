import Cartan.Spec.cartan_cylinder_minus_flux_balance
import Cartan.Lib.CylinderCellDivergence
import Cartan.Lib.CylinderSharedFaceTraces

namespace Cartan.Proof

open MovingWindowForms CylinderCellDivergence CylinderSharedFaceTraces

theorem cartan_cylinder_minus_flux_balance : Cartan.Spec.cartan_cylinder_minus_flux_balance := by
  intro moving param ref upper flux hp hr control test
  unfold adjustedValue
  simp_rw [local_balance hp hr upper (-1/256) control flux]
  rw [Finset.sum_sub_distrib, physical_sum hp upper control, boundary_sum hp hr]
  rfl

end Cartan.Proof
