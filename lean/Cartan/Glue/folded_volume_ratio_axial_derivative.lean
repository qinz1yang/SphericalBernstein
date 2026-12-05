import Cartan.Spec.folded_volume_ratio_axial_derivative
import Cartan.Spec.folded_axial_common_reference_germs
import Cartan.Spec.folded_ratio_slope_of_slice_germs
import Cartan.Spec.folded_axial_compact_clock_rate
import Cartan.Spec.folded_axial_reference_ratio_partials
import Cartan.Spec.folded_axial_reference_tube_velocity
import Cartan.Spec.folded_tube_invariant_covector_bound

namespace Cartan.Glue

theorem folded_volume_ratio_axial_derivative :
    Spec.folded_axial_common_reference_germs → Spec.folded_ratio_slope_of_slice_germs →
    Spec.folded_axial_compact_clock_rate → Spec.folded_axial_reference_ratio_partials →
    Spec.folded_axial_reference_tube_velocity → Spec.folded_tube_invariant_covector_bound →
    Spec.folded_volume_ratio_axial_derivative := by
  intro common transfer clock partials velocity compare moving dim dimension
  let param := SharpContinuation.parameter dim
  change Folded.BufferedTube moving param → _
  intro tube
  have dimReal : (8 : ℝ) ≤ (dim : ℝ) := by exact_mod_cast dimension
  have positive : 0 < param := div_pos (by norm_num) (by linarith : 0 < (dim : ℝ) - 1)
  obtain ⟨refRows, caps, buffer, left, leftLe, cutoff, cutoffPos, germs⟩ :=
    common moving dim dimension tube
  let reference := Folded.roundSection moving refRows
  have rate := clock param positive
  obtain ⟨size, sizeNonneg, jetAt⟩ := partials moving param refRows tube caps buffer _ rate
  obtain ⟨speed, speedNonneg, speedAt⟩ := velocity moving param refRows tube caps buffer _ rate
  obtain ⟨factor, factorNonneg, metricAt⟩ := compare reference param positive buffer speed speedNonneg
  have onReference : FoldedTubeVolumeJets.RatioSlopeOn param reference (Set.Iic left) (factor * size) := by
    intro time inside label angle regular small
    have nonpos : time ≤ 0 := le_trans inside leftLe
    exact (metricAt time label angle regular small (speedAt time nonpos label angle regular small)
      (FoldedAngularSpliceAssembly.ratio param reference)).trans
        (mul_le_mul_of_nonneg_left (jetAt time nonpos label angle regular small) factorNonneg)
  refine ⟨left, factor * size, mul_nonneg factorNonneg sizeNonneg, cutoff, cutoffPos, ?_⟩
  intro rows force ready
  exact transfer param (Folded.roundSection moving rows) reference (Set.Iic left) _
    (germs rows force ready) onReference

end Cartan.Glue
