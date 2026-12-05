import Cartan.Spec.folded_prescribed_graph_energy_volume_derivative
import Cartan.Proof.cartan_folded_smoothed_slice_buffer
import Cartan.Lib.FoldedTubeCayleyGapColumns
import Cartan.Lib.FoldedTubeHeightMeridian
import Cartan.Lib.FoldedTubeHeightPairing

noncomputable section

open Set Filter Topology
open scoped ContDiff InnerProductSpace

namespace Cartan.Proof

open Folded FoldedCenterPreparation SharpContinuation BindingCayleyColumns
open FoldedInteriorAngularChart FoldedBufferedVolumeRatio FoldedTubeHeightMeridian

private theorem buffered_height_metric {moving : MovingData} {param : ℝ} {rows : BandRows}
    (positive : 0 < param) (tube : BufferedTube moving param)
    (caps : SmoothCapRows (fittedRows moving param) rows) (buffer : SectionBuffer (roundSection moving rows))
    (time label height : ℝ) (inside : label ∈ Ioo 0 (Real.pi / 6)) (small : |height| ≤ 1 / 2 ^ 18) :
    let metric := tubeMetric (sectionSlice (roundSection moving rows)) param (center time label height)
    metric.PosDef ∧ metric 2 2 = 1 := by
  let points := sectionSlice (roundSection moving rows)
  have valid : label ∈ Icc (-(Real.pi / 6)) (Real.pi / 6) := ⟨by linarith [inside.1, Real.pi_pos], inside.2.le⟩
  have joint := slice_smooth moving tube rows caps buffer time label inside
  have curve : ContDiffAt ℝ ∞ (points time) label := joint.comp label (contDiffAt_const.prodMk contDiffAt_id)
  have unitCurve : ∀ᶠ arg in 𝓝 label, ‖points time arg‖ = 1 := by
    filter_upwards [Ioo_mem_nhds inside.1 inside.2] with arg validArg using slice_unit moving tube rows buffer time arg validArg
  obtain ⟨lower, lowerPos, stretch⟩ := stretch_at_time buffer
  obtain ⟨stretchLabel, stretchGaps⟩ := stretch time label height valid small
  have regular : along points time label height ≠ 0 := norm_pos_iff.mp (lowerPos.trans_le stretchLabel)
  have gaps (index : Fin 3) : sliceGap (parallelSlice points time label height) index ≠ 0 :=
    ((mul_pos lowerPos (source_gap_positive inside index)).trans_le (stretchGaps index)).ne'
  obtain ⟨labelCol, heightCol, perpendicular, normRay⟩ := meridian_columns (height := height) curve unitCurve
    (tangent_nonzero buffer time label valid)
  constructor
  · apply FoldedTubeHeightPairing.metric_posDef_of_kernel
    · change timeRate param time ≠ 0
      unfold timeRate
      positivity
    · exact FoldedTubeCayleyGapColumns.kernel_of_columns labelCol heightCol
        (FoldedTubeCayleyGapColumns.orbit_velocity_eq points time label height) gaps
        (independent_of_perp regular perpendicular normRay)
  · change ⟪coordinateDeriv (tubeChart points) (center time label height) 2,
        coordinateDeriv (tubeChart points) (center time label height) 2⟫_ℝ + 0 = 1
    rw [heightCol, inner_insert, real_inner_self_eq_norm_sq, normRay, add_zero]

theorem folded_prescribed_graph_energy_volume_derivative : Cartan.Spec.folded_prescribed_graph_energy_volume_derivative := by
  intro moving dim dimension tube
  let param := parameter dim
  have positive : 0 < param := by
    have size : (8 : ℝ) ≤ dim := by exact_mod_cast dimension
    exact div_pos (by norm_num) (by linarith : 0 < (dim : ℝ) - 1)
  obtain ⟨geomCut, geomPos, stable⟩ := cartan_folded_smoothed_slice_buffer moving dim dimension tube
  let cutoff : ℝ := min geomCut (1 / 65536)
  have cutoffPos : 0 < cutoff := lt_min geomPos (by norm_num)
  refine ⟨cutoff, cutoffPos, ?_⟩
  intro rows force ready axis unitAxis time label inside height small
  obtain ⟨bands, _, _, _, _, _, _, errors⟩ := ready
  have caps : SmoothCapRows (fittedRows moving param) rows := fun band => ⟨(bands band).1, (bands band).2.1⟩
  have close : SixJetClose (fittedRows moving param) rows geomCut := fun band order degree value valid =>
    ((bands band).2.2 order degree value valid).trans_le (min_le_left ..)
  let sectionMap := roundSection moving rows
  let coord := center time label height
  let err := volumeError param sectionMap force axis
  obtain ⟨metricPos, metricHeight⟩ := buffered_height_metric positive tube caps (stable rows caps close) time label height
    inside (small.trans (by norm_num))
  have gradient := (errors axis unitAxis time label height inside (small.trans (by norm_num))).2.2
  have scalar := FoldedTubeHeightPairing.component_sq_le metricPos (coordinateDeriv err coord) 2 metricHeight
  have bound : |coordinateDeriv err coord 2| ≤ cutoff := by
    apply (sq_le_sq₀ (abs_nonneg _) cutoffPos.le).mp
    rw [sq_abs]
    exact scalar.trans gradient.le
  have factor : 1 ≤ √(1 + (measureSlice (sectionSlice sectionMap) param time label).speed ^ 2) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith only [sq_nonneg (measureSlice (sectionSlice sectionMap) param time label).speed]
  change |deriv (fun arg => err (center time label arg)) height| ≤ _
  rw [← height_partial]
  exact (bound.trans (min_le_right ..)).trans (div_le_div_of_nonneg_right factor (by norm_num))

end Cartan.Proof
