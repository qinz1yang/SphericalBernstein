import Cartan.Spec.folded_gate_round_jacobi_kernel
import Cartan.Spec.folded_gate_signed_speed_ray_lift
import Cartan.Spec.folded_gate_angular_speed_axial_bound
import Cartan.Spec.folded_gate_angular_speed_binding_bound
import Cartan.Spec.round_graph_trace_jacobi_at_zero
import Cartan.Spec.folded_gate_angular_residual_normal_rate
import Cartan.Spec.folded_speed_zero_on_orbit_closure

namespace Cartan.Glue

open Set Folded SharpContinuation FoldedGateSpeedTransfer

theorem folded_gate_round_jacobi_kernel : Cartan.Spec.folded_gate_signed_speed_ray_lift →
    Cartan.Spec.folded_gate_angular_speed_axial_bound →
    Cartan.Spec.folded_gate_angular_speed_binding_bound →
    Cartan.Spec.round_graph_trace_jacobi_at_zero →
    Cartan.Spec.folded_gate_angular_residual_normal_rate →
    Cartan.Spec.folded_speed_zero_on_orbit_closure → Cartan.Spec.folded_gate_round_jacobi_kernel := by
  intro liftSpeed axialEstimate bindingEstimate roundRate compareRate extendZero
  intro moving dim large param tube rows caps sectionMap buffer force signedForce kernel
    time map height solution closedJet normal surface alignment speed smooth signed jacobi
  obtain ⟨angular, regular, continuous, odd, represents⟩ := liftSpeed moving dim large tube rows
    caps buffer force time map height solution closedJet normal surface speed smooth signed
  obtain ⟨axialBound, axial⟩ := axialEstimate moving dim large tube rows caps buffer force time map
    height solution closedJet normal surface speed smooth signed angular regular represents
  obtain ⟨bindingBound, binding⟩ := bindingEstimate moving dim large tube rows caps buffer force time
    map height solution closedJet normal surface speed smooth signed angular regular represents
  have vanishes := kernel time map height solution closedJet angular regular continuous odd
    ⟨max axialBound bindingBound, jetBound_of_halves axial binding⟩ (by
      intro beta label inside axis unit
      obtain ⟨patch, atPoint, rate⟩ := compareRate roundRate moving dim large tube rows caps buffer
        force signedForce time map height solution closedJet normal surface alignment speed smooth signed
        angular regular represents beta label inside axis unit
      rw [jacobi _ patch atPoint, sub_self] at rate
      exact rate)
  apply extendZero dim (physicalAngularGraph param sectionMap height) (range map) solution.image
    surface.closed speed smooth signed
  intro beta betaInside label labelInside axis unit
  have positive : 0 < param := by
    have dimension : (8 : ℝ) ≤ dim := by exact_mod_cast large
    exact div_pos (by norm_num) (by linarith : 0 < (dim : ℝ) - 1)
  rw [FoldedLogMeridianModel.sample_eq positive tube buffer height betaInside labelInside]
  exact (represents _ label labelInside axis unit).trans (by rw [vanishes _ label labelInside, zero_mul])

end Cartan.Glue
