import Cartan.Spec.folded_volume_ratio_binding_derivative
import Cartan.Lib.FoldedCommonCapSlices
import Cartan.Lib.FoldedRatioSlopeCongruence
import Cartan.Lib.FoldedBindingRatioEstimate
import Cartan.Proof.cartan_folded_smoothed_slice_buffer
import Cartan.Proof.cartan_folded_rows_smooth_relative
import Cartan.Proof.cartan_folded_binding_polar_meridian
import Cartan.Proof.cartan_binding_polar_curvature_extension
import Cartan.Proof.cartan_binding_meridian_inverse_metric

noncomputable section

open Set Filter
open scoped Topology

namespace Cartan.Proof

open Folded FoldedCenterPreparation FoldedTubeVolumeJets SharpContinuation

theorem folded_volume_ratio_binding_derivative : Cartan.Spec.folded_volume_ratio_binding_derivative := by
  intro moving dim dimension param tube
  have large : (8 : ℝ) ≤ dim := by exact_mod_cast dimension
  have positive : 0 < param := div_pos (by norm_num) (by linarith)
  obtain ⟨cutoff, cutoffPos, stable⟩ := cartan_folded_smoothed_slice_buffer moving dim dimension tube
  obtain ⟨reference, refCaps, refClose⟩ := cartan_folded_rows_smooth_relative moving param cutoff cutoffPos
  have refBuffer := stable reference refCaps refClose
  let refSection := roundSection moving reference
  obtain ⟨polar⟩ := cartan_folded_binding_polar_meridian moving param positive tube reference refCaps refBuffer
  obtain ⟨right, bound, nonneg, refSlope⟩ := FoldedBindingRatioEstimate.slope_on_right positive
    (cartan_binding_polar_curvature_extension param refSection positive polar)
    (cartan_binding_meridian_inverse_metric param refSection positive refBuffer polar)
  obtain ⟨low, high, _, _, highLt, window⟩ := FoldedCommonCapSlices.common_window tube
  obtain ⟨capRight, beyond⟩ := FoldedCommonCapSlices.right_of_window highLt
  refine ⟨max right (capRight + 1), bound, nonneg, cutoff, cutoffPos, ?_⟩
  intro rows force ready
  have caps : SmoothCapRows (fittedRows moving param) rows :=
    fun band => ⟨(ready.1 band).1, (ready.1 band).2.1⟩
  have close : SixJetClose (fittedRows moving param) rows cutoff := fun band => (ready.1 band).2.2
  have buffer := stable rows caps close
  intro time later label angle inLabel inAngle
  change max right (capRight + 1) ≤ time at later
  have strict : capRight < time := (lt_add_one capRight).trans_le ((le_max_right ..).trans later)
  have germ : sectionSlice (roundSection moving rows) =ᶠ[𝓝 time] sectionSlice refSection := by
    filter_upwards [Ioi_mem_nhds strict] with nearby inCap
    have outside : FoldedSlice.targetLevel nearby ∉ Icc low high := fun inside =>
      (beyond nearby inCap.le).not_ge inside.2
    exact (window rows caps buffer.radial nearby outside).trans (window reference refCaps refBuffer.radial nearby outside).symm
  exact (FoldedRatioSlopeCongruence.slope_eq (param := param) (coord := ![time, label, angle, 0, 0, 0]) germ).le.trans
    (refSlope time (show right ≤ time from (le_max_left right (capRight + 1)).trans later) label angle inLabel inAngle)

end Cartan.Proof
