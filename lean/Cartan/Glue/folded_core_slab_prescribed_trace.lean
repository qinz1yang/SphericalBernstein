import Cartan.Spec.folded_core_slab_prescribed_trace
import Cartan.Spec.folded_buffer_fitted_force_margin
import Cartan.Spec.folded_buffer_frozen_force_stability
import Cartan.Spec.cartan_folded_smoothed_slice_buffer
import Cartan.Spec.folded_prescribed_trace_volume_balance
import Cartan.Spec.folded_buffer_meridian_mean_conversion
import Cartan.Spec.folded_buffer_signed_mean_extension

namespace Cartan.Glue

open Folded FoldedCenterPreparation FoldedContactNormalVariation FoldedAngularSpliceAssembly
open SharpContinuation FoldedSlabPrescribedForce

theorem folded_core_slab_prescribed_trace :
    Cartan.Spec.folded_buffer_fitted_force_margin → Cartan.Spec.folded_buffer_frozen_force_stability →
    Cartan.Spec.cartan_folded_smoothed_slice_buffer → Cartan.Spec.folded_prescribed_trace_volume_balance →
    Cartan.Spec.folded_buffer_meridian_mean_conversion → Cartan.Spec.folded_buffer_signed_mean_extension →
    Cartan.Spec.folded_core_slab_prescribed_trace := by
  intro fitted stable buffered balance convertMean extendMean moving dim dimension param forces tube cylinder
  obtain ⟨fittedBound, margin, fittedAt⟩ := fitted moving dim dimension forces tube cylinder
  let allowance : ℝ := (1 / 2 ^ 30 - fittedBound) / 3
  have allowancePos : 0 < allowance := div_pos (sub_pos.mpr margin) (by norm_num)
  obtain ⟨stableCut, stablePos, stableRows⟩ := stable moving dim dimension tube cylinder allowance allowancePos
  obtain ⟨tubeCut, tubePos, bufferedRows⟩ := buffered moving dim dimension tube
  let cutoff := min tubeCut (min stableCut allowance)
  refine ⟨cutoff, lt_min tubePos (lt_min stablePos allowancePos), ?_⟩
  intro rows force prepared sectionMap _ time inTime map height solution gate graph model
  have caps : SmoothCapRows (fittedRows moving param) rows :=
    fun band => ⟨(prepared.1 band).1, (prepared.1 band).2.1⟩
  have close {limit : ℝ} (larger : cutoff ≤ limit) : SixJetClose (fittedRows moving param) rows limit :=
    fun band order small value inside => ((prepared.1 band).2.2 order small value inside).trans_le larger
  have buffer := bufferedRows rows caps (close (min_le_left ..))
  have stableAt := stableRows rows caps (close ((min_le_right ..).trans (min_le_left ..)))
  apply extendMean moving dim dimension tube rows caps buffer height solution.continuousHeight solution.odd
    gate.1 graph model (1 / 2 ^ 30)
  intro logq radial label interior
  have inLabels : label ∈ labels := ⟨by linarith [interior.1, Real.pi_pos], interior.2.le⟩
  have small := gate.1 logq label inLabels
  refine le_trans (le_of_eq (convertMean moving dim dimension tube rows caps buffer height solution.smoothHeight
    graph model logq radial label interior small)) ?_
  let angle := height logq label
  let jacobian := ratio param sectionMap logq label angle
  let radius := parallelWeight param sectionMap logq label 0
  let center := radius * graphTrace dim sectionMap 0 logq label
  let axis := Round.axis (⟨0, by omega⟩ : Fin dim)
  have axisUnit : ‖axis‖ = 1 := by simp [axis, Round.axis]
  let error := volumeError param sectionMap force axis ![logq, label, angle, 0, 0, 0]
  obtain ⟨_, _, _, _, _, _, _, errorAt⟩ := prepared
  have errorBound : |error| ≤ allowance :=
    ((errorAt axis axisUnit logq label angle interior (small.trans (by norm_num))).2.1.le).trans
      ((min_le_right ..).trans (min_le_right ..))
  obtain ⟨difference, lower⟩ := stableAt logq radial label interior angle small
  have centerBound : |center / jacobian| ≤ allowance + fittedBound := by
    let reference := frozenForce dim (roundSection moving (fittedRows moving param)) logq label angle
    calc
      |center / jacobian| = |(center / jacobian - reference) + reference| := by rw [sub_add_cancel]
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add difference (fittedAt logq radial label interior angle small))
  have equation := balance moving dim dimension tube rows buffer force time map height solution axis axisUnit
    logq label interior
  change parallelWeight param sectionMap logq label angle * graphTrace dim sectionMap height logq label =
    (1 - time) * (error + center) at equation
  rw [weight_eq_center_mul_ratio param sectionMap logq label angle] at equation
  have scaled : jacobian * (radius * graphTrace dim sectionMap height logq label) = (1 - time) * (error + center) := by
    calc
      _ = (radius * jacobian) * graphTrace dim sectionMap height logq label := by ring
      _ = _ := equation
  calc
    _ ≤ 2 * allowance + (allowance + fittedBound) := bound_of_volume_balance scaled inTime lower errorBound centerBound
    _ = 1 / 2 ^ 30 := by dsimp only [allowance]; ring

end Cartan.Glue
