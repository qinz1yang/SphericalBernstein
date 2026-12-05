import Cartan.Glue.folded_gate_bounded_signed_jacobi
import Cartan.Lib.FoldedGateJacobiCenterEstimate
import Cartan.Proof.folded_signed_speed_test_closure
import Cartan.Proof.folded_signed_speed_energy_definite
import Cartan.Proof.folded_gate_mixed_area_hessian_change
import Cartan.Proof.folded_gate_mixed_volume_bound
import Cartan.Proof.folded_gate_linearized_trace_testing

namespace Cartan.Proof

theorem folded_gate_bounded_signed_jacobi : Cartan.Spec.folded_gate_bounded_signed_jacobi :=
  Cartan.Glue.folded_gate_bounded_signed_jacobi
    Cartan.FoldedGateJacobiCenterEstimate.center_gap
    folded_signed_speed_test_closure
    folded_signed_speed_energy_definite
    folded_gate_mixed_area_hessian_change
    folded_gate_mixed_volume_bound
    folded_gate_linearized_trace_testing

end Cartan.Proof
