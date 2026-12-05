import Cartan.Spec.folded_slab_meridian_acceleration_stability
import Cartan.Lib.FoldedSixJetInverseChart
import Cartan.Lib.FoldedBarrierFittedRegularity
import Cartan.Lib.FoldedContactEulerGerms
import Cartan.Proof.folded_square_radial_stability
import Cartan.Proof.folded_square_reference_chart

noncomputable section

open Set Filter Function Topology

namespace Cartan.Proof

open Folded FoldedSquareTube FoldedCenterPreparation FoldedSixJetRowChart FoldedSixJetInverseChart
open FoldedHessianMeridianJet FoldedSlabDistanceFrame

set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

private abbrev ChartArgs := Parameter × Site

private def speedField (points : Field (Vec 3)) (param : ℝ) : Field ℝ :=
  fun time label => (measureSlice points param time label).speed

private theorem entry_of_germ {left right : Field (Vec 3)} (param : ℝ) {site : Site}
    (same : uncurry left =ᶠ[𝓝 site] uncurry right) :
    timeEntry left param site.1 site.2 = timeEntry right param site.1 site.2 := by
  have equalEntries := entries_germ param same
  have equalSpeed : uncurry (speedField left param) =ᶠ[𝓝 site] uncurry (speedField right param) := by
    filter_upwards [equalEntries] with pos eqn using congrFun eqn 2
  have drift : (measureSlice left param site.1 site.2).drift = (measureSlice right param site.1 site.2).drift :=
    congrFun equalEntries.eq_of_nhds 1
  exact congrArg₂ (· - ·) (congrArg₂ (· * ·) drift ((axis_germ equalSpeed 1).eq_of_nhds))
    (congrArg (timeRate param site.1 * ·) ((axis_germ equalSpeed 0).eq_of_nhds))

private theorem joint_entries {field : ChartArgs → Vec 3} {origin : ChartArgs} {param : ℝ}
    (positive : 0 ≤ param) (smooth : ContDiffAt ℝ 2 field origin)
    (crossNe : crossVec (field origin) (derivAxis 1 (fiberField field origin.1) origin.2.1 origin.2.2) ≠ 0)
    (lengthNe : ‖derivAxis 1 (fiberField field origin.1) origin.2.1 origin.2.2‖ ≠ 0) :
    ContDiffAt ℝ 1 (fun arg : ChartArgs => sliceNormal (fiberField field arg.1) arg.2.1 arg.2.2) origin ∧
      ContinuousAt (fun arg : ChartArgs => timeEntry (fiberField field arg.1) param arg.2.1 arg.2.2) origin := by
  let speed := fun arg : ChartArgs => speedField (fiberField field arg.1) param arg.2.1 arg.2.2
  have normal : ContDiffAt ℝ 1 (fun arg : ChartArgs => sliceNormal (fiberField field arg.1) arg.2.1 arg.2.2) origin :=
    SquareRoundSpatialModel.direction_regular (SquarePerturbedInverseChart.cross_regular (smooth.of_le (by decide))
      (axis_joint (order := 1) 1 smooth)) crossNe
  have rate : ContDiffAt ℝ 1 (fun arg : ChartArgs => timeRate param arg.2.1) origin := by
    unfold timeRate
    fun_prop (disch := positivity)
  have speedSmooth : ContDiffAt ℝ 1 speed origin :=
    (rate.smul (axis_joint (order := 1) 0 smooth)).inner ℝ normal
  have drift := continuousAt_pi.mp (entries_joint positive smooth crossNe lengthNe) 1
  exact ⟨normal, (drift.mul (axis_joint (field := speed) (order := 0) 1 speedSmooth).continuousAt).sub
    (rate.continuousAt.mul (axis_joint (field := speed) (order := 0) 0 speedSmooth).continuousAt)⟩

private def StableAt (reference actual : Field (Vec 3)) (param tolerance : ℝ) (site : Site) : Prop :=
  (∀ offset : ℝ, ContinuousAt (fun label => parallelSlice actual site.1 label offset) site.2) ∧
    |timeEntry actual param site.1 site.2 - timeEntry reference param site.1 site.2| ≤ tolerance

private theorem parallel_continuous {field : ChartArgs → Vec 3} {base : Parameter} {site : Site}
    {actual : Field (Vec 3)} (point : ContinuousAt field (base,site))
    (normal : ContinuousAt (fun arg : ChartArgs => sliceNormal (fiberField field arg.1) arg.2.1 arg.2.2) (base,site))
    (same : uncurry (fiberField field base) =ᶠ[𝓝 site] uncurry actual) (offset : ℝ) :
    ContinuousAt (fun label => parallelSlice actual site.1 label offset) site.2 := by
  let line := fun label : ℝ => (base,(site.1,label))
  have along : ContinuousAt line site.2 := by fun_prop
  have inSite : ContinuousAt (fun label : ℝ => (site.1,label)) site.2 := by fun_prop
  have pointCont : ContinuousAt (actual site.1) site.2 :=
    (point.comp (f := line) along).congr (same.comp_tendsto inSite.tendsto)
  have normalEq := FoldedContactEulerGerms.normal_germ (left := fiberField field base) (right := actual) same
  have normalCont : ContinuousAt (sliceNormal actual site.1) site.2 :=
    (normal.comp (f := line) along).congr (normalEq.comp_tendsto inSite.tendsto)
  exact ((continuousAt_const (y := Real.cos offset)).smul pointCont).add
    ((continuousAt_const (y := Real.sin offset)).smul normalCont)

private theorem local_stability {moving : MovingData} {param tolerance : ℝ} (positive : 0 ≤ param)
    (tube : BufferedTube moving param) (descent : RadialDescent (roundSection moving (fittedRows moving param)))
    (chart : FittedChart moving param) (margin : 0 < tolerance) {site : Site} (inside : site.2 ∈ labels) :
    ∀ᶠ arg : ChartArgs in 𝓝 (0,site), RadialDescent (sectionAt moving param arg.1) →
      StableAt (angularSlice moving param) (points moving param arg.1) param tolerance arg.2 := by
  let origin : ChartArgs := (0,site)
  obtain ⟨field, regular, germs⟩ := FoldedSixJetInverseChart.local_chart tube descent inside
  have zeroDescent : RadialDescent (sectionAt moving param 0) := by simpa only [sectionAt, rowsAt_zero] using descent
  have zeroGerm := germs.self_of_nhds zeroDescent
  change uncurry (fiberField field 0) =ᶠ[𝓝 site] uncurry (points moving param 0) at zeroGerm
  rw [points_zero] at zeroGerm
  have tangent : derivAxis 1 (fiberField field 0) site.1 site.2 = derivAxis 1 (angularSlice moving param) site.1 site.2 :=
    (axis_germ zeroGerm 1).eq_of_nhds
  have crossNe : crossVec (field origin) (derivAxis 1 (fiberField field 0) site.1 site.2) ≠ 0 := by
    rw [tangent, show field origin = angularSlice moving param site.1 site.2 from zeroGerm.eq_of_nhds]
    exact FoldedBarrierFittedRegularity.cross_ne tube chart _ inside
  have lengthNe : ‖derivAxis 1 (fiberField field 0) site.1 site.2‖ ≠ 0 := by
    rw [tangent]
    exact (FoldedHessianMeridianCharts.fitted_length (site := site) chart inside).ne'
  obtain ⟨normal,entry⟩ := joint_entries (origin := origin) positive (regular.of_le (by decide)) crossNe lengthNe
  let value := fun arg : ChartArgs => timeEntry (fiberField field arg.1) param arg.2.1 arg.2.2
  change ContinuousAt value origin at entry
  let freeze := fun arg : ChartArgs => ((0 : Parameter),arg.2)
  have freezeCont : ContinuousAt freeze origin := by fun_prop
  have small : ∀ᶠ arg : ChartArgs in 𝓝 origin, |value arg - value (freeze arg)| < tolerance :=
    (entry.sub (entry.comp (f := freeze) freezeCont)).abs.eventually (gt_mem_nhds (by simpa [freeze,origin] using margin))
  filter_upwards [germs,freezeCont.tendsto germs,small,regular.eventually (by decide),normal.eventually (by decide)]
    with arg actualGerm referenceGerm close smooth normalSmooth allowed
  have actual := actualGerm allowed
  have reference := referenceGerm zeroDescent
  change uncurry (fiberField field 0) =ᶠ[𝓝 arg.2] uncurry (points moving param 0) at reference
  rw [points_zero] at reference
  constructor
  · exact parallel_continuous (field := field) (base := arg.1) (site := arg.2) (actual := points moving param arg.1)
      smooth.continuousAt normalSmooth.continuousAt actual
  · have actualEq := entry_of_germ (left := fiberField field arg.1) (right := points moving param arg.1) param actual
    have referenceEq := entry_of_germ (left := fiberField field 0) (right := angularSlice moving param) param reference
    change |timeEntry (points moving param arg.1) param arg.2.1 arg.2.2 - timeEntry (angularSlice moving param) param arg.2.1 arg.2.2| ≤ tolerance
    rw [← actualEq, ← referenceEq]
    exact close.le

theorem folded_slab_meridian_acceleration_stability : Cartan.Spec.folded_slab_meridian_acceleration_stability := by
  intro moving dim dimension
  let param := SharpContinuation.parameter dim
  have positive : 0 < param := by
    have size : (8 : ℝ) ≤ dim := by exact_mod_cast dimension
    exact div_pos (by norm_num) (by linarith : 0 < (dim : ℝ) - 1)
  dsimp only
  intro tube tolerance margin
  obtain ⟨descent,bound,boundPos,radial⟩ := folded_square_radial_stability moving param tube
  have chart := folded_square_reference_chart moving param tube descent
  let window : Set Site := Icc (Real.log (1/3)) (Real.log 12) ×ˢ labels
  have compact : IsCompact window := isCompact_Icc.prod isCompact_Icc
  have uniform := compact.eventually_forall_of_forall_eventually (P := fun change site =>
    RadialDescent (sectionAt moving param change) → StableAt (angularSlice moving param) (points moving param change) param tolerance site)
    (fun site member => local_stability positive.le tube descent chart margin member.2)
  obtain ⟨radius,radiusPos,ball⟩ := Metric.eventually_nhds_iff.mp uniform
  let cutoff := min bound (radius / 2)
  have cutoffPos : 0 < cutoff := lt_min boundPos (half_pos radiusPos)
  refine ⟨cutoff,cutoffPos,?_⟩
  intro rows force ready time timeBound
  have caps : SmoothCapRows (fittedRows moving param) rows := fun band => ⟨(ready.1 band).1,(ready.1 band).2.1⟩
  have close : SixJetClose (fittedRows moving param) rows cutoff := fun band => (ready.1 band).2.2
  have smaller : SixJetClose (fittedRows moving param) rows bound := fun band order valid value hv =>
    (close band order valid value hv).trans_le (min_le_left ..)
  obtain ⟨change,normBound,rep⟩ := FoldedSixJetRowChart.represents_rows cutoffPos caps close
  have sectionEq : sectionAt moving param change = roundSection moving rows := by
    funext angle label
    exact SquareRoundSpatialModel.round_congr _ _ fun band => rep band _ (SquareRoundSpatialModel.native_mem
      (FoldedSlice.square_mem _ (Real.neg_one_le_sin _) (Real.sin_le_one _)))
  have inBall : dist change 0 < radius := by
    rw [dist_zero_right]
    exact normBound.trans_lt ((min_le_right ..).trans_lt (half_lt_self radiusPos))
  have inTime : time ∈ Icc (Real.log (1/3)) (Real.log 12) := by
    constructor
    · simpa only [Real.log_exp] using Real.log_le_log (by norm_num : (0 : ℝ) < 1/3) timeBound.1
    · simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos time) timeBound.2
  have stable (label : ℝ) (inside : label ∈ labels) :
      StableAt (angularSlice moving param) (sectionSlice (roundSection moving rows)) param tolerance (time,label) := by
    have result := ball (y := change) inBall (time,label) ⟨inTime,inside⟩ (sectionEq.symm ▸ radial rows caps smaller)
    simpa only [points,sectionEq] using result
  exact ⟨fun offset label inside => ((stable label inside).1 offset).continuousWithinAt,
    fun label inside => (stable label inside).2⟩

end Cartan.Proof
