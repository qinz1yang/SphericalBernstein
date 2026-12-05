import Cartan.Spec.folded_axial_prescribed_trace_residual
import Cartan.Spec.cartan_folded_smoothed_slice_buffer
import Cartan.Spec.folded_contact_euler_normal_speed
import Cartan.Spec.folded_parallel_signed_speed_density
import Cartan.Spec.folded_prescribed_trace_volume_balance

namespace Cartan.Glue

open Folded FoldedCenterPreparation SharpContinuation FoldedContactNormalVariation

theorem folded_axial_prescribed_trace_residual :
    Cartan.Spec.cartan_folded_smoothed_slice_buffer →
    Cartan.Spec.folded_contact_euler_normal_speed →
    Cartan.Spec.folded_parallel_signed_speed_density →
    Cartan.Spec.folded_prescribed_trace_volume_balance →
    Cartan.Spec.folded_axial_prescribed_trace_residual := by
  intro buffered euler jacobian balance moving dim dimBound param tube _
  obtain ⟨upper, upperPos, bufferedRows⟩ := buffered moving dim dimBound tube
  let bound : ℝ := 1 / 2 ^ 30
  refine ⟨min upper bound, lt_min upperPos (by norm_num [bound]), ?_⟩
  intro rows force prepared sectionMap trace centerBound time timeRange map height solution gate logq label regular
  have cap : SmoothCapRows (fittedRows moving param) rows :=
    fun band => ⟨(prepared.1 band).1, (prepared.1 band).2.1⟩
  have buffer := bufferedRows rows cap (fun band order small value inside =>
    ((prepared.1 band).2.2 order small value inside).trans_le (min_le_left ..))
  have inside := regular.2
  have heightBound := gate.1 logq label ⟨by linarith [inside.1, Real.pi_pos], inside.2.le⟩
  let weight := parallelWeight param sectionMap logq label
  let traceAt := fun field => graphTrace dim sectionMap field logq label
  obtain ⟨orientation, signUnit, speed⟩ := jacobian moving dim dimBound tube rows cap buffer logq label inside
  have converted (field : Field ℝ) (smooth : ChamberSmooth field) (small : |field logq label| ≤ 1 / 2 ^ 23) :
      trace field logq label = orientation * (weight (field logq label) * traceAt field) := by
    calc
      _ = signedSpeedDensity param sectionMap field logq label * traceAt field :=
        euler moving dim dimBound tube rows cap buffer field smooth logq label inside small
      _ = _ := by rw [speed field smooth small, mul_assoc]
  have atGraph := converted height solution.smoothHeight heightBound
  have atCenter : trace 0 logq label = orientation * (weight 0 * traceAt 0) :=
    converted 0 contDiff_const.contDiffOn (by norm_num)
  let axis := Round.axis (⟨0, by omega⟩ : Fin dim)
  have axisUnit : ‖axis‖ = 1 := by simp [axis, Round.axis]
  let err := volumeError param sectionMap force axis ![logq, label, height logq label, 0, 0, 0]
  obtain ⟨_, _, _, _, _, _, _, errorAt⟩ := prepared
  have errBound : |err| ≤ bound :=
    ((errorAt axis axisUnit logq label (height logq label) inside (heightBound.trans (by norm_num))).2.1.le).trans
      (min_le_right ..)
  have physical : weight (height logq label) * traceAt height = (1 - time) * (err + weight 0 * traceAt 0) :=
    balance moving dim dimBound tube rows buffer force time map height solution axis axisUnit logq label inside
  have residual : trace height logq label - trace 0 logq label =
      (1 - time) * (orientation * err) - time * trace 0 logq label := by
    rw [atGraph, physical, atCenter]
    ring
  rw [residual]
  have remaining := sub_nonneg.mpr timeRange.2
  calc
    _ ≤ |(1 - time) * (orientation * err)| + |time * trace 0 logq label| := abs_sub _ _
    _ = (1 - time) * |err| + time * |trace 0 logq label| := by
      simp only [abs_mul, abs_of_nonneg remaining, abs_of_nonneg timeRange.1, signUnit, one_mul]
    _ ≤ (1 - time) * bound + time * bound := add_le_add
      (mul_le_mul_of_nonneg_left errBound remaining) (mul_le_mul_of_nonneg_left (centerBound logq label regular) timeRange.1)
    _ = bound := by ring

end Cartan.Glue
