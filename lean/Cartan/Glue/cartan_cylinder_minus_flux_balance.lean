import Cartan.Spec.cartan_cylinder_minus_flux_balance
import Cartan.Spec.cylinder_window_mass_transport
import Cartan.Spec.cylinder_window_bare_cell
import Cartan.Spec.cylinder_window_integral_subdivision
import Cartan.Spec.cylinder_window_cell_green
import Cartan.Spec.cylinder_window_flux_telescoping
import Cartan.Spec.cylinder_window_exterior_trace

namespace Cartan.Glue

open CylinderWindowFlux

theorem cartan_cylinder_minus_flux_balance :
    Cartan.Spec.cylinder_window_mass_transport →
    Cartan.Spec.cylinder_window_bare_cell →
    Cartan.Spec.cylinder_window_integral_subdivision →
    Cartan.Spec.cylinder_window_cell_green →
    Cartan.Spec.cylinder_window_flux_telescoping →
    Cartan.Spec.cylinder_window_exterior_trace →
    Cartan.Spec.cartan_cylinder_minus_flux_balance := by
  intro mass bare subdivision green telescope exterior moving param ref upper flux hp hr control test
  let radial := radialFace param ref upper flux test
  let angular := angularFace param ref upper flux test
  change (∑ cell : Cell .cylinder, cellEnergy moving param ref upper flux true test cell) = _
  calc
    _ = ∑ cell : Cell .cylinder,
        (physicalCell moving param upper test cell - cellBoundary radial angular cell) := by
      apply Finset.sum_congr rfl
      intro cell _
      rw [green mass moving param ref upper flux hp hr control test cell,
        bare mass moving param ref upper flux hp hr test cell]
    _ = _ := by
      rw [Finset.sum_sub_distrib, subdivision mass moving param upper hp control test,
        telescope radial angular, exterior mass param ref upper flux hp hr test] <;> rfl

end Cartan.Glue
