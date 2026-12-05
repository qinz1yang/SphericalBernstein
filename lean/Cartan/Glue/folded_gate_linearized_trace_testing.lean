import Cartan.Spec.folded_gate_linearized_trace_testing
import Cartan.Spec.cartan_folded_smoothed_slice_buffer
import Cartan.Spec.folded_contact_euler_normal_speed
import Cartan.Spec.folded_parallel_signed_speed_density
import Cartan.Spec.folded_chamber_oriented_euler_rate
import Cartan.Spec.folded_sampled_weighted_trace_rate
import Cartan.Spec.folded_compact_test_euler_rate

namespace Cartan.Glue

open Folded FoldedCenterPreparation SharpContinuation FoldedGateJacobiTesting

theorem folded_gate_linearized_trace_testing :
    Spec.cartan_folded_smoothed_slice_buffer → Spec.folded_contact_euler_normal_speed →
    Spec.folded_parallel_signed_speed_density → Spec.folded_chamber_oriented_euler_rate →
    Spec.folded_sampled_weighted_trace_rate → Spec.folded_compact_test_euler_rate →
    Spec.folded_gate_linearized_trace_testing := by
  intro prepare euler normal orient sample testEuler moving dim dimension param tube _
  obtain ⟨cutoff, positive, bufferAt⟩ := prepare moving dim dimension tube
  refine ⟨cutoff, positive, ?_⟩
  intro rows force ready sectionMap
  have caps : SmoothCapRows (fittedRows moving param) rows :=
    fun band => ⟨(ready.1 band).1, (ready.1 band).2.1⟩
  have buffer : SectionBuffer sectionMap := bufferAt rows caps (fun band => (ready.1 band).2.2)
  obtain ⟨orientation, unitSign, transfer⟩ := orient euler normal moving dim dimension tube rows caps buffer
  intro time map height solution jet speed smoothSpeed axis unitAxis kernel test
  have heightBound (logq label : ℝ) (inside : label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6)) :
      |height logq label| ≤ 1 / 2 ^ 23 :=
    jet.1 logq label ⟨by linarith [inside.1, Real.pi_pos], inside.2.le⟩
  let load : Field ℝ := fun logq label =>
    deriv (fun angle : ℝ => volumeError param sectionMap force axis ![logq, label, angle, 0, 0, 0])
      (height logq label) * speed logq label
  have weighted := sample dim sectionMap buffer force ready.2.2.2.2.1 time axis height speed
    (fun beta label inside => ⟨sub_eq_zero.mpr (solution.trace beta label inside axis unitAxis),
      kernel beta label inside⟩)
  have paramPos : 0 < param := by
    have size : (8 : ℝ) ≤ dim := by exact_mod_cast dimension
    exact div_pos (by norm_num) (by linarith : (0 : ℝ) < dim - 1)
  have paired := testEuler moving param paramPos tube rows caps buffer height speed solution.smoothHeight
    smoothSpeed heightBound (orientation * (1 - (time : ℝ))) load (fun logq label inside => by
      simpa only [mul_assoc] using transfer height speed solution.smoothHeight smoothSpeed logq label
        inside (heightBound logq label inside) ((1 - (time : ℝ)) * load logq label) (weighted logq label inside)) test
  have signed : areaPairing param sectionMap height speed test =
      -(orientation * (1 - (time : ℝ))) * volumePairing dim sectionMap force axis height speed test := by
    simpa only [volumePairing, load, mul_assoc, sectionMap, param] using paired
  simp only [signed, abs_mul, abs_neg, unitSign, one_mul]

end Cartan.Glue
