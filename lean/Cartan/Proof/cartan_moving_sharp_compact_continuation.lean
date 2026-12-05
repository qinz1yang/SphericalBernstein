import Cartan.Glue.cartan_moving_sharp_compact_continuation
import Cartan.Glue.folded_closed_gate_prescribed_branch
import Cartan.Glue.folded_gate_local_time_homeomorphism
import Cartan.Glue.round_signed_prescribed_implicit_graph
import Cartan.Proof.cartan_folded_smoothed_slice_buffer
import Cartan.Proof.folded_endpoint_chamber_negative_deformation
import Cartan.Proof.folded_gate_bounded_signed_jacobi
import Cartan.Proof.folded_gate_meridian_coorientation
import Cartan.Proof.folded_gate_round_jacobi_kernel
import Cartan.Proof.folded_gate_short_normal_equation_iff
import Cartan.Proof.folded_gate_smooth_image_compactness
import Cartan.Proof.folded_gate_transport_sphere_parametrizations
import Cartan.Proof.folded_gate_zero_graph_seed
import Cartan.Proof.folded_prescribed_graph_energy_estimate
import Cartan.Proof.folded_sharp_graph_height_and_slope
import Cartan.Proof.folded_smoothed_chamber_hessian_budget
import Cartan.Proof.folded_upgrade_fixed_normal_jets
import Cartan.Proof.folded_zero_trace_endpoint_geometry
import Cartan.Proof.round_closed_surface_cutoff_retraction
import Cartan.Proof.round_holder_graph_compact_image
import Cartan.Proof.round_signed_graph_residual_derivative
import Cartan.Proof.round_signed_holder_graph_bootstrap
import Cartan.Proof.round_signed_holder_jacobi_isomorphism
import Cartan.Proof.round_signed_third_jet_holder_lift

namespace Cartan.Proof

theorem cartan_moving_sharp_compact_continuation : Cartan.Spec.cartan_moving_sharp_compact_continuation := by
  refine Glue.cartan_moving_sharp_compact_continuation
    folded_smoothed_chamber_hessian_budget
    folded_prescribed_graph_energy_estimate
    folded_sharp_graph_height_and_slope
    (Glue.folded_closed_gate_prescribed_branch
      folded_gate_zero_graph_seed
      folded_gate_bounded_signed_jacobi
      folded_gate_smooth_image_compactness
      (Glue.folded_gate_local_time_homeomorphism
        cartan_folded_smoothed_slice_buffer
        folded_gate_meridian_coorientation
        folded_gate_round_jacobi_kernel
        (Glue.round_signed_prescribed_implicit_graph
          round_closed_surface_cutoff_retraction
          round_signed_third_jet_holder_lift
          round_signed_graph_residual_derivative
          round_signed_holder_jacobi_isomorphism
          round_signed_holder_graph_bootstrap
          round_holder_graph_compact_image)
        folded_gate_short_normal_equation_iff
        folded_upgrade_fixed_normal_jets)
      folded_gate_transport_sphere_parametrizations)
    folded_zero_trace_endpoint_geometry
    folded_endpoint_chamber_negative_deformation

end Cartan.Proof
