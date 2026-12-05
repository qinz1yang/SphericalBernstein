import Cartan.Spec.folded_axial_height_extension
import Cartan.Proof.cartan_folded_smoothed_slice_buffer
import Cartan.Lib.FoldedAxialRadiusDerivatives
import Cartan.Lib.FoldedAxialRadiusSlope
import Cartan.Lib.FoldedAxialRadiusExtension

noncomputable section

namespace Cartan.Proof

open Folded SharpContinuation FoldedCenterPreparation

theorem folded_axial_height_extension : Cartan.Spec.folded_axial_height_extension := by
  intro moving dim lower param tube _
  have hp : 0 < param := by
    have large : (1 : ℝ) < (dim : ℝ) := by exact_mod_cast (show 1 < dim by omega)
    exact div_pos (by norm_num) (sub_pos.mpr large)
  obtain ⟨cutoff, cutoffPos, prepare⟩ := cartan_folded_smoothed_slice_buffer moving dim lower tube
  refine ⟨cutoff, cutoffPos, ?_⟩
  intro rows force ready time _ surface height solution jet
  have cap : SmoothCapRows (fittedRows moving param) rows := fun band =>
    ⟨(ready.1 band).1, (ready.1 band).2.1⟩
  have buffer := prepare rows cap (fun band => (ready.1 band).2.2)
  obtain ⟨bound, nonneg, chart⟩ := FoldedAxialRadiusDerivatives.derivative_bounds tube rows cap buffer
  apply FoldedAxialRadiusExtension.of_partial_bounds (bound := 1 / √param + 2 * bound)
    (by positivity) solution.continuousHeight solution.smoothHeight
  intro radius hr label hl
  obtain ⟨radial, angular, regular⟩ := chart radius hr label hl
  have both := FoldedAxialRadiusSlope.partial_bounds hp hr.1 hl jet radial angular regular
  exact ⟨both.1, both.2.trans (by linarith [show 0 ≤ 1 / √param by positivity])⟩

end Cartan.Proof
