import Cartan.Spec.folded_sharp_axial_barrier
import Cartan.Spec.folded_axial_prepared_barrier_drop
import Cartan.Spec.folded_axial_zero_trace_bound
import Cartan.Spec.folded_axial_prescribed_trace_residual
import Cartan.Spec.folded_axial_height_extension
import Cartan.Spec.folded_axial_support_trace_test
import Cartan.Spec.folded_axial_signed_ratio_comparison

namespace Cartan.Glue

private theorem amplitude_bound {amp solution center barrier : ℝ}
    (residual : |solution - center| ≤ 1 / 2 ^ 30)
    (drop : amp * (barrier - center) ≤ -(3 / 4) * amp ^ 2)
    (contact : amp * (solution - barrier) < amp ^ 2 / 4) : |amp| ≤ 2 / 2 ^ 30 := by
  by_contra! large
  have product := mul_le_mul_of_nonneg_left residual (abs_nonneg amp)
  rw [← abs_mul] at product
  have lower := (abs_le.mp product).1
  have scaled := mul_le_mul_of_nonneg_left large.le (abs_nonneg amp)
  nlinarith only [lower, drop, contact, scaled, sq_abs amp]

theorem folded_sharp_axial_barrier :
    Cartan.Spec.folded_axial_prepared_barrier_drop → Cartan.Spec.folded_axial_zero_trace_bound →
    Cartan.Spec.folded_axial_prescribed_trace_residual → Cartan.Spec.folded_axial_height_extension →
    Cartan.Spec.folded_axial_support_trace_test → Cartan.Spec.folded_axial_signed_ratio_comparison →
    Cartan.Spec.folded_sharp_axial_barrier := by
  intro drop center residual extend contact compareHeight moving dim dimension param forces tube cylinder
  obtain ⟨cutoff, positive, common⟩ := (drop moving dim dimension tube cylinder).and <|
    (center moving dim dimension forces tube cylinder).and <|
    (residual moving dim dimension tube cylinder).and <|
    (extend moving dim dimension tube cylinder).and (contact moving dim dimension tube cylinder)
  refine ⟨cutoff, positive, ?_⟩
  intro rows force prepared sectionMap _ time inTime map height solution gate boundary nonneg edge
  obtain ⟨dropAt, centerAt, residualAt, extendAt, contactAt⟩ := common rows force prepared
  obtain ⟨value, extension⟩ := extendAt time inTime map height solution gate
  have atSolution := residualAt centerAt time inTime map height solution gate
  apply compareHeight height value extension solution.odd (1 / 2 ^ 23) boundary (2 / 2 ^ 30)
    (by norm_num) nonneg (by norm_num) (fun logq label _ valid => gate.1 logq label valid) edge
  intro amp site nonzero small support
  have admissible : |amp| ≤ 1 / 2 ^ 20 := small.trans (by norm_num)
  have slack := div_pos (sq_pos_of_ne_zero (abs_pos.mp nonzero)) (by norm_num : (0 : ℝ) < 4)
  obtain ⟨logq, label, regular, _, nearContact⟩ := contactAt time inTime map height solution gate
    value extension amp site nonzero admissible support (amp ^ 2 / 4) slack
  exact amplitude_bound (atSolution logq label regular) (dropAt logq label regular amp admissible) nearContact

end Cartan.Glue
