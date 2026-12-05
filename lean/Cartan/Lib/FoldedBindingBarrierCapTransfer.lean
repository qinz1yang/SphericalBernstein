import Cartan.Lib.FoldedContactTraceLocality
import Cartan.Lib.FoldedBarrierAmplitudeTransfer
import Cartan.Lib.FoldedHessianMeridianUniform
import Cartan.Spec.folded_binding_prepared_barrier_drop

noncomputable section

namespace Cartan.FoldedBindingBarrierCapTransfer

open Set Filter Topology Folded FoldedCenterPreparation FoldedSquareTube SquarePerturbedCapLevels
open FoldedBindingBarrierComparison

abbrev traceAt (points : Field (Vec 3)) (param time label amp : ℝ) : ℝ :=
  contactTrace points param (fun _ angle => amp * shape angle) time label

set_option maxHeartbeats 1400000 in
theorem cap_germ {data : MovingData} {param : ℝ} (tube : BufferedTube data param)
    (desc : RadialDescent (roundSection data (fittedRows data param)))
    {rows : BandRows} (caps : SmoothCapRows (fittedRows data param) rows)
    (hasDescent : RadialDescent (roundSection data rows)) {site : ℝ × ℝ}
    (outside : FoldedSlice.targetLevel site.1 ∉ middleLevels data param) :
    Function.uncurry (sectionSlice (roundSection data rows)) =ᶠ[𝓝 site]
      Function.uncurry (angularSlice data param) := by
  have cont : ContinuousAt (fun arg : ℝ × ℝ => FoldedSlice.targetLevel arg.1) site := by
    unfold FoldedSlice.targetLevel
    fun_prop (disch := positivity)
  filter_upwards [cont.eventually_mem ((compact_levels tube).isClosed.isOpen_compl.mem_nhds outside)] with point hp
  let square := FoldedSlice.targetLevel point.1
  have inside := Ioo_subset_Icc_self (FoldedSlice.targetLevel_mem point.1)
  let original := roundSection data (fittedRows data param)
  let radial := SquareRadialSelector.root original square point.2
  obtain ⟨hr, levelEq⟩ := SquareRadialSelector.root_spec desc inside point.2
  change radial ∈ Icc (0 : ℝ) 1 at hr
  change SquareRadialSelector.level original radial point.2 = square at levelEq
  have cap : FoldedRadialRowCollars.InCap radial := by
    by_contra hn
    exact hp ⟨(radial, SquareRadialSelector.regularLabel point.2), FoldedRadialRowCollars.middle_of_not_cap hr
      (SquareRadialSelector.regularLabel_mem _) hn,
      (SquareRadialSelector.level_regularLabel data _ radial point.2).trans levelEq⟩
  have eqn : roundSection data rows (SquareRadialSelector.beta radial) point.2 =
      original (SquareRadialSelector.beta radial) point.2 := by
    apply SquareRoundSpatialModel.round_congr
    intro band
    rw [SquareRadialSelector.sin_beta_sq hr]
    exact (caps band).2 _ (FoldedRadialRowCollars.native_closed_mem hr) (cap.imp LT.lt.le LT.lt.le)
  have rootEq := SquareRadialSelector.eq_root hasDescent inside hr
    (show SquareRadialSelector.level (roundSection data rows) radial point.2 = square by
      rw [SquareRadialSelector.level, eqn]; exact levelEq)
  change sliceAtSquare (roundSection data rows) square point.2 = angularSlice data param point.1 point.2
  rw [← FittedSquareLevels.fitted_at_log]
  change sliceAtSquare (roundSection data rows) square point.2 = sliceAtSquare original square point.2
  exact congrArg (fun sample => direction (FoldedSlice.nonaxial sample))
    ((congrArg (fun rad => roundSection data rows (SquareRadialSelector.beta rad) point.2) rootEq.symm).trans eqn)

theorem of_middle_error (middleError : ∀ (data : MovingData) (dim : ℕ), 8 ≤ dim →
    let param := SharpContinuation.parameter dim
    BufferedTube data param → CylinderBounds data param → SharpContinuation.FineCenters data dim (fun rows _ =>
      ∀ time label, FoldedSlice.targetLevel time ∈ middleLevels data param → 11 ≤ Real.exp time →
      label ∈ Ioo 0 (Real.pi / 6) →
      let err := traceAt (sectionSlice (roundSection data rows)) param time label -
        traceAt (angularSlice data param) param time label
      ∀ scale : ℝ, |scale| ≤ 1 / 2 ^ 20 → DifferentiableAt ℝ err scale ∧ |deriv err scale| ≤ 1 / 4)) :
    Spec.folded_binding_prepared_barrier_drop := by
  intro data dim hd tube cylinder
  let param := SharpContinuation.parameter dim
  obtain ⟨desc, bound, positive, stability⟩ := Proof.folded_square_radial_stability data param tube
  have radial : SharpContinuation.FineCenters data dim (fun rows _ => RadialDescent (roundSection data rows)) := by
    refine ⟨bound, positive, ?_⟩
    intro rows force ready
    exact stability rows (fun band => ⟨(ready.1 band).1, (ready.1 band).2.1⟩)
      (fun band => (ready.1 band).2.2)
  obtain ⟨cut, hc, allRows⟩ := radial.and (middleError data dim hd tube cylinder)
  refine ⟨cut, hc, ?_⟩
  intro rows force ready time label amp hq hl ha
  have caps : SmoothCapRows (fittedRows data param) rows := fun band => ⟨(ready.1 band).1, (ready.1 band).2.1⟩
  obtain ⟨hasDescent, middle⟩ := allRows rows force ready
  let before := traceAt (angularSlice data param) param time label
  let after := traceAt (sectionSlice (roundSection data rows)) param time label
  have old := ((cylinder.ends time label amp hl ha).2 hq)
  have oldDrop : amp * (before amp - before 0) ≤ -(amp ^ 2) := by
    simpa only [before, traceAt, shape, zero_mul, Folded.contactDrop] using old
  have close : |(after amp - after 0) - (before amp - before 0)| ≤ 1 / 4 * |amp| := by
    by_cases hm : FoldedSlice.targetLevel time ∈ middleLevels data param
    · exact FoldedBarrierAmplitudeTransfer.increment_error ha (fun scale small => (middle time label hm hq hl scale small).1)
        (fun scale small => (middle time label hm hq hl scale small).2)
    · have same := cap_germ tube desc caps hasDescent (site := (time,label)) hm
      have eqn : after = before := funext fun scale => (FoldedContactTraceLocality.trace_germ param
        (fun _ angle => scale * shape angle) same).self_of_nhds
      rw [eqn, sub_self, abs_zero]
      positivity
  have drop := FoldedBarrierAmplitudeTransfer.signed_drop oldDrop close
  norm_num only [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] at drop
  simpa only [after, increment, traceAt, param, zero_mul] using drop

end Cartan.FoldedBindingBarrierCapTransfer
