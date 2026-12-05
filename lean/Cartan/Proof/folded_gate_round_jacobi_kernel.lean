import Cartan.Glue.folded_gate_round_jacobi_kernel
import Cartan.Lib.NormalGraphJacobi
import Cartan.Proof.folded_gate_signed_speed_ray_lift
import Cartan.Proof.folded_gate_angular_speed_axial_bound
import Cartan.Proof.folded_gate_angular_speed_binding_bound
import Cartan.Proof.folded_gate_angular_residual_normal_rate
import Cartan.Proof.folded_speed_zero_on_orbit_closure

namespace Cartan.Proof

theorem folded_gate_round_jacobi_kernel : Cartan.Spec.folded_gate_round_jacobi_kernel := by
  apply Cartan.Glue.folded_gate_round_jacobi_kernel folded_gate_signed_speed_ray_lift
    folded_gate_angular_speed_axial_bound folded_gate_angular_speed_binding_bound ?_
    folded_gate_angular_residual_normal_rate folded_speed_zero_on_orbit_closure
  intro dim _ surface normal unit point patch atPoint speed smooth
  obtain ⟨center, domain, member, parametrizes⟩ := atPoint
  have chart : NormalTube.IsNormalChart (Round.inSpace surface) normal patch.chart domain :=
    ⟨parametrizes, by rintro _ ⟨target, _, rfl⟩; exact mem_sphere_zero_iff_norm.mp target.property, unit⟩
  simpa only [center] using chart.hasDerivAt_graphTrace member (smooth.of_le (by simp))

end Cartan.Proof
