import Cartan.Spec.folded_volume_ratio_axial_derivative
import Cartan.Lib.FoldedAxialRatioPullback
import Cartan.Lib.FoldedVolumeRatioGermTransfer
import Cartan.Lib.FoldedPreparedMassControl
import Cartan.Proof.cartan_folded_rows_smooth_relative
import Cartan.Proof.cartan_folded_smoothed_slice_buffer

noncomputable section

open Set

namespace Cartan.Proof

open Folded FoldedCenterPreparation SharpContinuation

theorem folded_volume_ratio_axial_derivative : Cartan.Spec.folded_volume_ratio_axial_derivative := by
  intro moving dim dimension param tube
  have positive : 0 < param := SignedFocalAreaRadial.parameter_pos (by omega)
  obtain ⟨cut, cutPos, stable⟩ := cartan_folded_smoothed_slice_buffer moving dim dimension tube
  obtain ⟨reference, refCaps, refClose⟩ := cartan_folded_rows_smooth_relative moving param cut cutPos
  have refBuffer := stable reference refCaps refClose
  obtain ⟨bound, nonneg, refSlope⟩ := FoldedAxialRatioPullback.reference_bound positive tube refCaps refBuffer
  obtain ⟨window, compact, agree⟩ := FoldedPreparedMassControl.cap_germs tube
  obtain ⟨bottom, lower⟩ := compact.bddBelow
  refine ⟨min 0 (bottom - 1), bound, nonneg, cut, cutPos, ?_⟩
  intro rows force ready time left label height inside band
  have timeLe : time ≤ min (0 : ℝ) (bottom - 1) := left
  have nonpos : time ≤ 0 := timeLe.trans (min_le_left ..)
  have caps : SmoothCapRows (fittedRows moving param) rows := fun index => ⟨(ready.1 index).1, (ready.1 index).2.1⟩
  have close : SixJetClose (fittedRows moving param) rows cut := fun index => (ready.1 index).2.2
  have outside : time ∉ window := by
    intro mem
    have htime := left.trans (min_le_right (0 : ℝ) (bottom - 1))
    linarith [lower mem]
  have same := (agree rows caps (stable rows caps close).radial (time,label) outside inside).trans
    (agree reference refCaps refBuffer.radial (time,label) outside inside).symm
  exact (FoldedVolumeRatioGermTransfer.length_eq param ![time,label,height,0,0,0] same).trans_le
    (refSlope time nonpos label height inside band)

end Cartan.Proof
