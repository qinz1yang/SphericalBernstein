import Cartan.Spec.folded_axial_zero_trace_bound
import Cartan.Spec.cartan_folded_smoothed_slice_buffer
import Cartan.Spec.folded_center_zero_euler_radius_trace
import Cartan.Spec.folded_compact_force_stripped_cofactor
import Cartan.Spec.folded_dilated_center_trace_conversion
import Cartan.Spec.folded_source_force_conversion_bound
import Cartan.Spec.folded_fixed_source_trace_stability

namespace Cartan.Glue

open FoldedSourceForceTrace FoldedCenterPreparation

theorem folded_axial_zero_trace_bound :
    Spec.cartan_folded_smoothed_slice_buffer →
    Spec.folded_center_zero_euler_radius_trace →
    Spec.folded_compact_force_stripped_cofactor →
    Spec.folded_dilated_center_trace_conversion →
    Spec.folded_source_force_conversion_bound →
    Spec.folded_fixed_source_trace_stability →
    Spec.folded_axial_zero_trace_bound := by
  intro buffer euler cofactor dilation sourceEstimate stability moving dim dimension
  let param := SharpContinuation.parameter dim
  change Folded.compactForceBounds moving param → Folded.BufferedTube moving param →
    Folded.CylinderBounds moving param → _
  intro compact tube cylinder
  have paramPos : 0 < param := by
    have lower : (8 : ℝ) ≤ dim := by exact_mod_cast dimension
    exact div_pos (by norm_num) (by linarith : 0 < (dim : ℝ) - 1)
  obtain ⟨scalar, gradient, _, _, margin, _, estimates⟩ := compact.2
  have certified := sourceEstimate moving param tube cylinder scalar
    (fun radial angular inside => (estimates radial angular inside).1)
  have fittedBound (beta label : ℝ) (inside : interior beta label) :
      |radiusTrace dim param (compactPoint moving param) beta label| ≤ 2 * scalar := by
    rw [dilation moving dim dimension tube beta label inside,
      cofactor moving param paramPos tube beta label inside]
    exact certified beta label inside
  obtain ⟨bufferCut, bufferPos, bufferAt⟩ := buffer moving dim dimension tube
  let error := 1 / 2 ^ 30 - 2 * scalar
  obtain ⟨traceCut, tracePos, traceAt⟩ := stability moving dim dimension tube error (sub_pos.mpr margin)
  refine ⟨min bufferCut traceCut, lt_min bufferPos tracePos, ?_⟩
  intro rows force ready trace logq label regular
  let original := Folded.fittedRows moving param
  have caps : SmoothCapRows original rows := fun band => ⟨(ready.1 band).1, (ready.1 band).2.1⟩
  have close (cut : ℝ) (larger : min bufferCut traceCut ≤ cut) : SixJetClose original rows cut :=
    fun band order bound value inside => ((ready.1 band).2.2 order bound value inside).trans_le larger
  let sectionMap := Folded.roundSection moving rows
  let beta := Folded.sectionBeta sectionMap logq label
  have buffered := bufferAt rows caps (close bufferCut (min_le_left ..))
  obtain ⟨inside, traceEq⟩ := euler moving dim dimension tube rows caps buffered logq label regular.2
  have changeBound := traceAt rows caps (close traceCut (min_le_right ..)) beta label inside
  let prepared := radiusTrace dim param sectionMap beta label
  let fitted := radiusTrace dim param (compactPoint moving param) beta label
  calc
    |contactTrace (Folded.sectionSlice sectionMap) param 0 logq label| = |prepared| := traceEq
    _ ≤ |prepared - fitted| + |fitted| := by
      simpa only [sub_add_cancel] using (abs_add_le (prepared - fitted) fitted)
    _ ≤ error + 2 * scalar := add_le_add changeBound (fittedBound beta label inside)
    _ = 1 / 2 ^ 30 := sub_add_cancel _ _

end Cartan.Glue
