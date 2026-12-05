import Cartan.Spec.folded_binding_prepared_barrier_drop
import Cartan.Spec.folded_binding_tail_trace_agreement
import Cartan.Spec.folded_binding_compact_slice_four_jets
import Cartan.Spec.folded_binding_euler_secant_oscillation
import Cartan.Spec.folded_binding_wall_secant_zero
import Cartan.Spec.folded_binding_center_mass_margin
import Cartan.Spec.folded_binding_raw_secant_transfer
import Cartan.Lib.FittedSquareLevels

namespace Cartan.Glue

open FoldedBindingTrialFlux

theorem folded_binding_prepared_barrier_drop :
    Spec.folded_binding_tail_trace_agreement → Spec.folded_binding_compact_slice_four_jets →
    Spec.folded_binding_euler_secant_oscillation → Spec.folded_binding_wall_secant_zero →
    Spec.folded_binding_center_mass_margin → Spec.folded_binding_raw_secant_transfer →
    Spec.folded_binding_prepared_barrier_drop := by
  intro tail compactJets oscillation wallZero massMargin transfer moving dim dimBound tube cylinder
  let param := SharpContinuation.parameter dim
  let reference := angularSlice moving param
  have paramPos : 0 < param := by
    have dimReal : (8 : ℝ) ≤ dim := by exact_mod_cast dimBound
    exact div_pos (by norm_num) (by change 0 < (dim : ℝ) - 1; linarith)
  have fitted : Folded.sectionSlice (Folded.roundSection moving (Folded.fittedRows moving param)) = reference :=
    funext (FittedSquareLevels.fitted_at_log moving param)
  obtain ⟨roof, above, tailFine⟩ := tail moving dim dimBound tube
  obtain ⟨tolerance, positive, estimate⟩ := oscillation moving dim dimBound tube cylinder roof above
    (1 / 32768) (by norm_num)
  have jetsFine := compactJets moving dim dimBound tube roof above tolerance positive
  have massFine := massMargin moving dim dimBound tube
  obtain ⟨cutoff, cutoffPos, common⟩ := tailFine.and (jetsFine.and massFine)
  refine ⟨cutoff, cutoffPos, ?_⟩
  intro rows force prepared time label amp onEnd inside small
  let actual := Folded.sectionSlice (Folded.roundSection moving rows)
  obtain ⟨onTail, jets, masses⟩ := common rows force prepared
  have drop : amp * change reference param time label amp ≤ -(amp ^ 2) :=
    (cylinder.ends time label amp inside small).2 onEnd
  change amp * FoldedBindingTrialFlux.change actual param time label amp ≤ -(3 / 4) * amp ^ 2
  by_cases past : roof < time
  · have same := onTail time label amp past inside small
    change FoldedBindingTrialFlux.change actual param time label amp =
      FoldedBindingTrialFlux.change reference param time label amp at same
    rw [same]
    linarith [sq_nonneg amp]
  · have inStrip : time ∈ Set.Icc (Real.log 11) roof :=
      ⟨(Real.log_le_iff_le_exp (by norm_num)).2 onEnd, le_of_not_gt past⟩
    have wallActual : secant actual param time (Real.pi / 6) amp = 0 := wallZero moving rows param time amp
    have wallReference : secant reference param time (Real.pi / 6) amp = 0 := by
      rw [← fitted]
      exact wallZero moving _ param time amp
    have oscill := estimate actual jets time inStrip label inside amp small
    dsimp only at oscill
    change |(secant actual param time label amp - secant reference param time label amp) -
      (secant actual param time (Real.pi / 6) amp - secant reference param time (Real.pi / 6) amp)| ≤ _ at oscill
    rw [wallActual, wallReference, sub_zero, sub_zero] at oscill
    obtain ⟨lower, relative⟩ := masses time label onEnd inside
    exact transfer reference actual param time label amp paramPos inside lower relative oscill drop

end Cartan.Glue
