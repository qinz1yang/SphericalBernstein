import Cartan.Spec.folded_sharp_regular_tube_level_bounds
import Cartan.Spec.cartan_folded_smoothed_slice_buffer
import Cartan.Spec.folded_level_chamber_value_bound
import Cartan.Spec.folded_level_chamber_dual_transfer
import Cartan.Spec.folded_level_signed_chart_symmetry
import Cartan.Spec.folded_level_regular_ray_dual_readout
import Cartan.Spec.folded_unit_tube_regular_ray_closure

namespace Cartan.Glue

open AngularCylinder FoldedSharpTubeLevelChart

theorem folded_sharp_regular_tube_level_bounds :
    Cartan.Spec.cartan_folded_smoothed_slice_buffer →
    Cartan.Spec.folded_level_chamber_value_bound →
    Cartan.Spec.folded_level_chamber_dual_transfer →
    Cartan.Spec.folded_level_signed_chart_symmetry →
    Cartan.Spec.folded_level_regular_ray_dual_readout →
    Cartan.Spec.folded_unit_tube_regular_ray_closure →
    Cartan.Spec.folded_sharp_regular_tube_level_bounds := by
  intro buffer scalar transfer reflect readout density moving dim dimension param tube cylinder
  have paramPos : 0 < param := by
    have large : (1 : ℝ) < dim := by exact_mod_cast (show 1 < dim by omega)
    exact div_pos (by norm_num) (sub_pos.mpr large)
  have buffered : SharpContinuation.FineCenters moving dim (fun rows _ =>
      FoldedCenterPreparation.SectionBuffer (Folded.roundSection moving rows)) := by
    obtain ⟨cutoff, positive, atRows⟩ := buffer moving dim dimension tube
    exact ⟨cutoff, positive, fun rows _ ready => atRows rows
      (fun band => ⟨(ready.1 band).1, (ready.1 band).2.1⟩) (fun band => (ready.1 band).2.2)⟩
  obtain ⟨cutoff, positive, common⟩ := buffered.and <|
    (scalar moving dim dimension tube cylinder).and (transfer moving dim dimension tube cylinder)
  refine ⟨cutoff, positive, ?_⟩
  intro rows force ready sectionMap height graph model quotient smooth rayLaw
  obtain ⟨sectionBuffer, scalarAt, transferAt⟩ := common rows force ready
  have caps : FoldedCenterPreparation.SmoothCapRows (Folded.fittedRows moving param) rows :=
    fun band => ⟨(ready.1 band).1, (ready.1 band).2.1⟩
  let points := Folded.sectionSlice sectionMap
  have positiveBounds (logq label amplitude : ℝ) (interior : label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6))
      (small : |amplitude| < 1 / 2 ^ 22) :
      |value points param logq label amplitude| ≤ 97 ∧ dualLength points param logq label amplitude ≤ 24001 := by
    have wide := small.le.trans (by norm_num : (1 : ℝ) / 2 ^ 22 ≤ 1 / 2 ^ 15)
    have fittedSq := (cylinder.metric logq label amplitude interior wide).2.2.2.2.2
    have fitted : dualLength (angularSlice moving param) param logq label amplitude ≤ 24000 :=
      (Real.sqrt_le_sqrt fittedSq.le).trans_eq (Real.sqrt_sq (by norm_num))
    exact ⟨scalarAt logq label interior amplitude small,
      (transferAt logq label interior amplitude small).trans (by linarith only [fitted])⟩
  have signedBounds (logq label amplitude : ℝ) (interior : |label| ∈ Set.Ioo (0 : ℝ) (Real.pi / 6))
      (small : |amplitude| < 1 / 2 ^ 22) :
      |value points param logq label amplitude| ≤ 97 ∧ dualLength points param logq label amplitude ≤ 24001 := by
    rcases le_or_gt 0 label with nonneg | neg
    · exact positiveBounds logq label amplitude (by simpa only [abs_of_nonneg nonneg] using interior) small
    · obtain ⟨sameValue, sameLength⟩ := reflect moving param paramPos tube rows caps sectionBuffer
        logq label interior amplitude small
      rw [sameValue, sameLength]
      exact positiveBounds logq (-label) (-amplitude) (by simpa only [abs_of_neg neg] using interior)
        (by simpa only [abs_neg] using small)
  have onSites (sample : Point 6) (site : sample ∈ regularSites param sectionMap) :
      |quotient sample| ≤ 97 ∧ length (grad quotient sample) ≤ 24001 := by
    rcases sample with ⟨time, angular⟩
    obtain ⟨logq, label, amplitude, rotation, interior, small, clock, angularEq⟩ := site
    change angular = FoldedSharpLevelCoordinates.orbitRay sectionMap rotation logq label amplitude at angularEq
    subst angular
    rw [rayLaw logq label interior amplitude small rotation time clock,
      readout moving param paramPos tube rows caps sectionBuffer height graph model quotient smooth rayLaw
        logq label interior amplitude small rotation time clock]
    exact signedBounds logq label amplitude interior small
  intro point inside unit
  have limit := density moving param paramPos tube rows caps sectionBuffer height graph model point inside unit
  have regular := smooth.contDiffAt (graph.tube_open.mem_nhds inside)
  exact ⟨ContinuousWithinAt.closure_le limit regular.continuousAt.abs.continuousWithinAt
      continuousWithinAt_const (fun sample site => (onSites sample site).1),
    ContinuousWithinAt.closure_le limit (gradLength_continuousAt regular).continuousWithinAt
      continuousWithinAt_const (fun sample site => (onSites sample site).2)⟩

end Cartan.Glue
