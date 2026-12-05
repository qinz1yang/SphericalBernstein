import Cartan.Glue.cartan_physical_distance_local_parameter_openness
import Cartan.Glue.cartan_physical_distance_minimal_graph
import Cartan.Glue.physical_distance_localized_energy_limit_holder_trace
import Cartan.Glue.physical_distance_shifted_hessian_inverse
import Cartan.Glue.physical_weak_trace_ball_interior_schauder
import Cartan.Proof.cartan_physical_distance_closed_parameter_set
import Cartan.Proof.cartan_physical_distance_energy_gap_kernel
import Cartan.Proof.cartan_physical_distance_gaussian_gate_improvement
import Cartan.Proof.cartan_physical_distance_mass_gap_l2
import Cartan.Proof.cartan_physical_distance_terminal_graph_regularity
import Cartan.Proof.coercive_form_riesz_test_sequence
import Cartan.Proof.physical_distance_chart_energy_and_mass_tests
import Cartan.Proof.physical_distance_gate_first_jet_neighborhood
import Cartan.Proof.physical_distance_hessian_coercive_test_form
import Cartan.Proof.physical_distance_hessian_local_weak_coefficients
import Cartan.Proof.physical_distance_local_euler_residual
import Cartan.Proof.physical_distance_remove_compact_mass_shift
import Cartan.Proof.physical_distance_signed_holder_inclusion
import Cartan.Proof.physical_distance_solution_holder_trace
import Cartan.Proof.physical_schauder_finite_graph_atlas
import Cartan.Proof.physical_weak_trace_ball_pairing_limit
import Cartan.Proof.physical_weak_trace_chart_sobolev_completion
import Cartan.Proof.physical_weak_trace_cover_energy_recovery
import Cartan.Proof.physical_weak_trace_localizes_holder_load
import Cartan.Proof.physical_weak_trace_signed_atlas_extension
import Cartan.Proof.weak_trace_ball_compact_jet_limit
import Cartan.Proof.weak_trace_ball_finite_patching
import Cartan.Proof.weak_trace_ball_mollified_data
import Cartan.Proof.weak_trace_ball_smooth_interior_rep
import Cartan.Proof.weak_trace_ball_smooth_l2_estimate
import Cartan.Proof.weak_trace_ball_variational_replacements

namespace Cartan.Proof

theorem cartan_physical_distance_minimal_graph : Cartan.Spec.cartan_physical_distance_minimal_graph := by
  have interiorSchauder : Spec.physical_weak_trace_ball_interior_schauder :=
    Glue.physical_weak_trace_ball_interior_schauder
      weak_trace_ball_mollified_data
      weak_trace_ball_variational_replacements
      weak_trace_ball_smooth_interior_rep
      weak_trace_ball_smooth_l2_estimate
      weak_trace_ball_compact_jet_limit
      weak_trace_ball_finite_patching
  have traceLimit : Spec.physical_distance_localized_energy_limit_holder_trace :=
    Glue.physical_distance_localized_energy_limit_holder_trace
      physical_weak_trace_localizes_holder_load
      physical_weak_trace_chart_sobolev_completion
      physical_weak_trace_ball_pairing_limit
      interiorSchauder
      physical_weak_trace_signed_atlas_extension
      physical_weak_trace_cover_energy_recovery
  have shiftedInverse : Spec.physical_distance_shifted_hessian_inverse :=
    Glue.physical_distance_shifted_hessian_inverse
      physical_schauder_finite_graph_atlas
      physical_distance_chart_energy_and_mass_tests
      physical_distance_hessian_coercive_test_form
      physical_distance_hessian_local_weak_coefficients
      coercive_form_riesz_test_sequence
      traceLimit
  have parameterOpenness : Spec.cartan_physical_distance_local_parameter_openness :=
    Glue.cartan_physical_distance_local_parameter_openness
      physical_distance_signed_holder_inclusion
      physical_distance_solution_holder_trace
      physical_distance_local_euler_residual
      shiftedInverse
      physical_distance_remove_compact_mass_shift
      physical_distance_gate_first_jet_neighborhood
  exact Glue.cartan_physical_distance_minimal_graph
    cartan_physical_distance_mass_gap_l2
    cartan_physical_distance_energy_gap_kernel
    cartan_physical_distance_gaussian_gate_improvement
    parameterOpenness
    cartan_physical_distance_closed_parameter_set
    cartan_physical_distance_terminal_graph_regularity

end Cartan.Proof
