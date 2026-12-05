import Cartan.Glue.physical_distance_solution_holder_trace
import Cartan.Glue.physical_schauder_chart_euler_equation
import Cartan.Glue.short_signed_area_variation_calibration
import Cartan.Proof.physical_schauder_finite_graph_atlas
import Cartan.Proof.physical_schauder_chart_linear_data
import Cartan.Proof.schauder_atlas_c2_first_jet_lipschitz
import Cartan.Proof.lipschitz_nondivergence_hessian_one_eighth
import Cartan.Proof.schauder_atlas_second_jet_extension
import Cartan.Proof.physical_short_displaced_meridian_regular
import Cartan.Proof.physical_displaced_density_integrable_on_chamber
import Cartan.Proof.physical_short_positive_orbit_identification
import Cartan.Proof.physical_short_graph_reflection_doubling
import Cartan.Proof.physical_open_tube_signed_line
import Cartan.Proof.short_graph_variation_signed_projection
import Cartan.Proof.schauder_patch_compact_test_lift
import Cartan.Proof.schauder_tube_density_regular
import Cartan.Proof.schauder_patch_area_variation_formula
import Cartan.Proof.schauder_patch_weak_to_chart_equation

namespace Cartan.PhysicalDistanceHolderTraceConditional

theorem of_positive_regular_meridian_area_formula :
    Cartan.Spec.positive_regular_meridian_area_formula →
      Cartan.Spec.physical_distance_solution_holder_trace := by
  intro positiveArea
  apply Cartan.Glue.physical_distance_solution_holder_trace
  · exact Cartan.Proof.physical_schauder_finite_graph_atlas
  · apply Cartan.Glue.physical_schauder_chart_euler_equation
    · apply Cartan.Glue.short_signed_area_variation_calibration
      · exact positiveArea
      · exact Cartan.Proof.physical_short_displaced_meridian_regular
      · exact Cartan.Proof.physical_displaced_density_integrable_on_chamber
      · exact Cartan.Proof.physical_short_positive_orbit_identification
      · exact Cartan.Proof.physical_short_graph_reflection_doubling
      · exact Cartan.Proof.physical_open_tube_signed_line
    · exact Cartan.Proof.short_graph_variation_signed_projection
    · exact Cartan.Proof.schauder_patch_compact_test_lift
    · exact Cartan.Proof.schauder_tube_density_regular
    · exact Cartan.Proof.schauder_patch_area_variation_formula
    · exact Cartan.Proof.schauder_patch_weak_to_chart_equation
  · exact Cartan.Proof.schauder_atlas_c2_first_jet_lipschitz
  · exact Cartan.Proof.physical_schauder_chart_linear_data
  · exact Cartan.Proof.lipschitz_nondivergence_hessian_one_eighth
  · exact Cartan.Proof.schauder_atlas_second_jet_extension

end Cartan.PhysicalDistanceHolderTraceConditional
