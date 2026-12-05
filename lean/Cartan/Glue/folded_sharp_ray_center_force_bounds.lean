import Cartan.Spec.folded_sharp_ray_center_force_bounds
import Cartan.Spec.folded_sharp_center_fitted_unstripping
import Cartan.Spec.folded_sharp_center_converted_jet_margins
import Cartan.Spec.folded_sharp_center_row_jet_stability
import Cartan.Spec.folded_sharp_center_regular_trace_profile
import Cartan.Spec.folded_sharp_center_chart_gradient_length
import Cartan.Spec.folded_sharp_center_regular_ray_closure
import Cartan.Proof.cartan_folded_smoothed_slice_buffer

namespace Cartan.Glue

open Folded FoldedCenterPreparation FoldedSlabTraceCoordinates

theorem folded_sharp_ray_center_force_bounds :
    Cartan.Spec.folded_sharp_center_fitted_unstripping →
    Cartan.Spec.folded_sharp_center_converted_jet_margins →
    Cartan.Spec.folded_sharp_center_row_jet_stability →
    Cartan.Spec.folded_sharp_center_regular_trace_profile →
    Cartan.Spec.folded_sharp_center_chart_gradient_length →
    Cartan.Spec.folded_sharp_center_regular_ray_closure →
    Cartan.Spec.folded_sharp_ray_center_force_bounds := by
  intro unstrip margins stability physical gradientLength closeRays moving dim large param compact tube cylinder
  have positive : 0 < param := by
    have one_lt : (1 : ℝ) < dim := by exact_mod_cast (show 1 < dim by omega)
    exact div_pos (by norm_num) (sub_pos.mpr one_lt)
  let original := fittedRows moving param
  let fitted := roundSection moving original
  let model := weightedCenter dim param fitted
  obtain ⟨valueBound, slopeBound, valueRoom, slopeRoom, fittedAt⟩ :=
    margins moving param positive compact tube cylinder model (unstrip moving dim large tube)
  let tolerance : ℝ := min (1 / 2 ^ 30 - valueBound) (1 / 128 - slopeBound)
  have tolerancePos : 0 < tolerance := lt_min (sub_pos.mpr valueRoom) (sub_pos.mpr slopeRoom)
  have valueBudget : valueBound + tolerance ≤ 1 / 2 ^ 30 := by
    linarith only [show tolerance ≤ 1 / 2 ^ 30 - valueBound from min_le_left ..]
  have slopeBudget : slopeBound + tolerance ≤ 1 / 128 := by
    linarith only [show tolerance ≤ 1 / 128 - slopeBound from min_le_right ..]
  obtain ⟨jetCut, jetPos, compare⟩ := stability moving dim large tube tolerance tolerancePos
  obtain ⟨bufferCut, bufferPos, prepare⟩ := Cartan.Proof.cartan_folded_smoothed_slice_buffer moving dim large tube
  refine ⟨min jetCut bufferCut, lt_min jetPos bufferPos, ?_⟩
  intro rows force ready sectionMap height graph presented field smooth law
  have caps : SmoothCapRows original rows := fun band => ⟨(ready.1 band).1, (ready.1 band).2.1⟩
  have withinCut {bound : ℝ} (larger : min jetCut bufferCut ≤ bound) : SixJetClose original rows bound :=
    fun band order degree value inside => ((ready.1 band).2.2 order degree value inside).trans_le larger
  have buffer := prepare rows caps (withinCut (min_le_right ..))
  have changedAt := compare rows caps (withinCut (min_le_left ..)) buffer
  obtain ⟨profileDiff, readProfile⟩ := physical moving dim large tube rows caps buffer
  have values := readProfile height graph presented field law
  have slopes := gradientLength moving param positive tube rows caps buffer height graph presented
    (weightedCenter dim param sectionMap) field profileDiff smooth values
  refine closeRays moving param positive tube rows caps buffer height graph presented field
    (1 / 2 ^ 30) (1 / 128) smooth ?_
  intro logq label regular offset small reflected rotation time clock
  have initial := fittedAt logq label regular offset small
  have changeBound := changedAt logq label regular offset small
  have valueEq := values logq label regular offset small reflected rotation time clock
  have slopeEq := slopes logq label regular offset small reflected rotation time clock
  exact ⟨valueEq.le.trans (changeBound.1.trans ((add_le_add initial.1 (le_refl tolerance)).trans valueBudget)),
    slopeEq.le.trans (changeBound.2.trans ((add_le_add initial.2 (le_refl tolerance)).trans slopeBudget))⟩

end Cartan.Glue
