import Cartan.Spec.folded_binding_solution_contact_residual
import Cartan.Spec.folded_fitted_source_trace_density_margin
import Cartan.Spec.folded_source_trace_density_row_stability
import Cartan.Spec.cartan_folded_smoothed_slice_buffer
import Cartan.Spec.folded_prepared_slice_hessian_coefficients
import Cartan.Spec.folded_prescribed_contact_density_identity
import Cartan.Spec.folded_volume_error_height_segment
import Cartan.Lib.FoldedSquareInverse

namespace Cartan.Glue

open Folded SharpContinuation

set_option maxHeartbeats 360000 in
theorem folded_binding_solution_contact_residual :
    Spec.folded_fitted_source_trace_density_margin →
    Spec.folded_source_trace_density_row_stability →
    Spec.cartan_folded_smoothed_slice_buffer →
    Spec.folded_prepared_slice_hessian_coefficients →
    Spec.folded_prescribed_contact_density_identity →
    Spec.folded_volume_error_height_segment →
    Spec.folded_binding_solution_contact_residual := by
  intro fitted stable buffer coefficients convert integrate moving dim dimBound param compact tube cylinder
  obtain ⟨bound, margin, fittedAt⟩ := fitted moving dim dimBound compact tube cylinder
  have close := stable moving dim dimBound tube (1 / 2 ^ 30 - bound) (sub_pos.mpr margin)
  obtain ⟨bufferCut, bufferPos, bufferAt⟩ := buffer moving dim dimBound tube
  have fineBuffer : FineCenters moving dim (fun rows _ =>
      FoldedCenterPreparation.SectionBuffer (roundSection moving rows)) := by
    refine ⟨bufferCut, bufferPos, ?_⟩
    intro rows force prepared
    exact bufferAt rows (fun band => ⟨(prepared.1 band).1, (prepared.1 band).2.1⟩)
      (fun band => (prepared.1 band).2.2)
  have budgets := coefficients moving dim dimBound tube cylinder 1 zero_lt_one
  obtain ⟨cutoff, positive, atRows⟩ := (close.and fineBuffer).and budgets
  refine ⟨cutoff, positive, ?_⟩
  intro rows force prepared sectionMap small time timeRange map height solution gate logq label _ inside
  obtain ⟨⟨closeAt, buffered⟩, _, _, _, budgetAt⟩ := atRows rows force prepared
  have signedLabel : label ∈ SharpContinuation.labels :=
    ⟨le_trans (neg_nonpos.mpr (by positivity)) inside.1.le, inside.2.le⟩
  let beta := sectionBeta sectionMap logq label
  have source : interior beta label := ⟨(FoldedSquareInverse.sectionBeta_facts buffered logq signedLabel).1, inside⟩
  let center := FoldedBindingSourceLoad.density dim sectionMap beta label
  let original := FoldedBindingSourceLoad.density dim (roundSection moving (fittedRows moving param)) beta label
  have centerBound : |center| ≤ 1 / 2 ^ 30 := calc
    |center| = |(center - original) + original| := by rw [sub_add_cancel]
    _ ≤ |center - original| + |original| := abs_add_le ..
    _ ≤ (1 / 2 ^ 30 - bound) + bound := add_le_add (closeAt beta label source) (fittedAt beta label source)
    _ = _ := sub_add_cancel ..
  let axis : Vec dim := EuclideanSpace.single (⟨0, by omega⟩ : Fin dim) 1
  have unitAxis : ‖axis‖ = 1 := by simp [axis]
  let amp := height logq label
  let err := fun value : ℝ => volumeError param sectionMap force axis ![logq, label, value, 0, 0, 0]
  let speed := Real.sqrt (1 + (measureSlice (sectionSlice sectionMap) param logq label).speed ^ 2)
  have ampBound : |amp| ≤ 1 / 2 ^ 23 := gate.1 logq label signedLabel
  obtain ⟨bands, _, _, _, smoothForce, _, _, densityAt⟩ := prepared
  have centerZero : err 0 = 0 := (densityAt axis unitAxis logq label 0 inside (by norm_num)).1
  have changeBound : |err amp - err 0| ≤ speed / 65536 * |amp| :=
    integrate dim sectionMap force smoothForce small axis unitAxis logq label inside amp ampBound
  rw [centerZero, sub_zero] at changeBound
  have speedBudget : speed ≤ 1301 / 1000 := by
    have raw := (budgetAt logq label inside).2.1
    simp only [FoldedChamberHessianFiber.dataAt] at raw
    exact raw
  have speedBound : speed / 65536 ≤ 2 / 65536 :=
    div_le_div_of_nonneg_right (speedBudget.trans (by norm_num)) (by norm_num)
  have errBound := changeBound.trans (mul_le_mul speedBound ampBound (abs_nonneg amp) (by norm_num))
  have identity := convert moving dim dimBound tube rows (fun band => (bands band).1) buffered
    force time map height solution gate logq label inside axis unitAxis
  calc
    |FoldedBindingBarrierComparison.increment dim sectionMap height logq label| =
        |(1 - time) * err amp - time * center| := identity
    _ ≤ |(1 - time) * err amp| + |time * center| := abs_sub ..
    _ ≤ |err amp| + |center| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr timeRange.2), abs_of_nonneg timeRange.1]
      exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self 1 timeRange.1))
        (mul_le_of_le_one_left (abs_nonneg _) timeRange.2)
    _ ≤ (2 / 65536) * (1 / 2 ^ 23) + 1 / 2 ^ 30 := add_le_add errBound centerBound
    _ ≤ _ := by norm_num

end Cartan.Glue
