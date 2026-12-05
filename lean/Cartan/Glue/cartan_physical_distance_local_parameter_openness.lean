import Cartan.Spec.cartan_physical_distance_local_parameter_openness
import Cartan.Spec.physical_distance_signed_holder_inclusion
import Cartan.Spec.physical_distance_solution_holder_trace
import Cartan.Spec.physical_distance_local_euler_residual
import Cartan.Spec.physical_distance_shifted_hessian_inverse
import Cartan.Spec.physical_distance_remove_compact_mass_shift
import Cartan.Spec.physical_distance_gate_first_jet_neighborhood

open Set Filter
open scoped Topology ContDiff

namespace Cartan.Glue

theorem cartan_physical_distance_local_parameter_openness :
    Cartan.Spec.physical_distance_signed_holder_inclusion →
    Cartan.Spec.physical_distance_solution_holder_trace →
    Cartan.Spec.physical_distance_local_euler_residual →
    Cartan.Spec.physical_distance_shifted_hessian_inverse →
    Cartan.Spec.physical_distance_remove_compact_mass_shift →
    Cartan.Spec.physical_distance_gate_first_jet_neighborhood →
    Cartan.Spec.cartan_physical_distance_local_parameter_openness := by
  intro spaces regular euler shifted unshift stable dim center normal hdim tube bounds
    time height solves gate kernel
  obtain ⟨strong, target, inclusion, compactInclusion, sameTrace⟩ := spaces dim center normal tube
  have holder := regular dim center normal hdim tube bounds time height solves gate
  obtain ⟨residual, smooth, zeroResidual, zeros, hessian⟩ :=
    euler dim center normal hdim tube bounds time height solves gate holder strong target
  obtain ⟨shift, _, shiftedInverse⟩ := shifted dim center normal hdim tube bounds height solves.1
    gate holder strong target inclusion _ sameTrace hessian
  have inverse := unshift dim center height strong target inclusion _ shift hessian kernel
    compactInclusion shiftedInverse
  have order : (1 : ℕ∞ω) ≠ 0 := by norm_num
  let branch := smooth.implicitFunction order inverse
  have base : branch (time : ℝ) = 0 := smooth.implicitFunction_apply_self order inverse
  have near : Tendsto branch (𝓝 (time : ℝ)) (𝓝 (0 : strong.Carrier)) := by
    rw [← base]
    exact (smooth.contDiffAt_implicitFunction order inverse).continuousAt
  have graphNear : Tendsto (fun other : ℝ => (other, branch other)) (𝓝 (time : ℝ))
      (𝓝 ((time : ℝ), (0 : strong.Carrier))) := tendsto_id.prodMk_nhds near
  have gated := stable dim center normal hdim tube bounds height solves.1 gate strong
  have nearby : ∀ᶠ other : ℝ in 𝓝 (time : ℝ), ∃ field,
      Cartan.PhysicalDistanceHomotopy.Solves dim center other field ∧
        Cartan.PhysicalDistanceHomotopy.Gate dim center field (1 / 2000) := by
    filter_upwards [graphNear.eventually zeros, smooth.eventually_apply_implicitFunction order inverse,
      near.eventually gated] with other equation onBranch inGate
    exact ⟨_, equation.2.mp (onBranch.trans zeroResidual), inGate⟩
  apply mem_interior_iff_mem_nhds.mpr
  exact (continuous_subtype_val.tendsto time).eventually nearby

end Cartan.Glue
