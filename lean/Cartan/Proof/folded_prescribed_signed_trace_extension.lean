import Cartan.Spec.folded_prescribed_signed_trace_extension
import Cartan.Lib.FoldedPositiveSheetMeanMotions
import Cartan.Lib.FoldedPrescribedForceRaySymmetry
import Cartan.Lib.CylinderUnitTimeReflection
import Cartan.Lib.FoldedEndpointAngularFrame

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Cartan.Proof

set_option maxHeartbeats 2400000

open AngularCylinder Folded FoldedCenterPreparation FoldedSharpLevelCoordinates SharpContinuation
open FoldedPrescribedCylinderPullback FoldedCoreSlab FoldedBufferedMeanRayMotions FoldedPositiveSheetMeanMotions
open CylinderUnitTimeReflection
open FoldedBindingDisk (Rotation)

private theorem positive_label {label : ℝ} (valid : label ∈ Icc (0 : ℝ) (Real.pi/6)) : label ∈ labels :=
  ⟨by linarith [valid.1,Real.pi_pos],valid.2⟩

private theorem closed_meridian {param : ℝ} {moving : MovingData} {rows : BandRows} {height : Field ℝ} {graph : LevelGraph 6}
    (positive : 0 < param) (tube : BufferedTube moving param) (cap : SmoothCapRows (fittedRows moving param) rows)
    (buffer : SectionBuffer (roundSection moving rows))
    (heightCont : ContinuousOn (Function.uncurry height) (univ ×ˢ labels))
    (size : ∀ logq label, label ∈ labels → |height logq label| ≤ 1/2^23)
    (pres : Presentation param (roundSection moving rows) height graph) {prescribed : Point 6 → ℝ}
    (forceCont : Continuous prescribed) (regular : RegularEquation param (roundSection moving rows) height graph prescribed)
    (logq : ℝ) {label : ℝ} (valid : label ∈ Icc (0 : ℝ) (Real.pi/6)) :
    let point := ray param (roundSection moving rows) logq label (height logq label) 1
    weightedMean (radialDrift param) graph.defining point = prescribed point := by
  let sectionMap := roundSection moving rows
  let domain := Ioo (0 : ℝ) (Real.pi/6)
  let path := fun arg => ray param sectionMap logq arg (height logq arg) 1
  let clock := timeAt param logq
  let mean := weightedMean (radialDrift param) graph.defining
  have full := positive_label valid
  have small := (size logq label full).trans_lt (by norm_num : (1:ℝ)/2^23 < 1/2^22)
  have member := carrier_ray pres positive logq full small 1
  obtain ⟨_,tang,across⟩ := amplitude_transverse (logq := logq) pres positive full small 1
  have nonzero := CylinderCarrierDifferentialMotion.length_ne_of_transverse member tang across
  have radiusCont : Continuous (radialVariable param) := by
    change Continuous (fun arg => radialVariable param arg)
    simp only [radialVariable,ite_eq_right positive.ne']; fun_prop
  have driftCont : ContinuousAt (radialDrift param) clock := by
    unfold radialDrift
    apply ContinuousAt.div
    · exact continuousAt_const.sub (continuousAt_const.mul (radiusCont.continuousAt.pow 2))
    · exact radiusCont.continuousAt.mul (Real.continuous_sqrt.continuousAt.comp ((radiusCont.continuousAt.pow 2).add continuousAt_const))
    · rw [show radialVariable param clock = _ from time_radius positive logq]; positivity
  have mc : ContinuousAt mean (path label) := CylinderSignedMeanTransport.weightedMean_continuousAt
    (graph.smooth_defining.contDiffAt (graph.tube_open.mem_nhds member.1)) nonzero driftCont
  have coord : Continuous (fun arg : ℝ => (logq,arg)) := continuous_const.prodMk continuous_id
  have amp : ContinuousWithinAt (height logq) domain label :=
    (heightCont (logq,label) ⟨mem_univ _,full⟩).comp coord.continuousAt.continuousWithinAt
      (fun _ ha => ⟨mem_univ _,positive_label (Ioo_subset_Icc_self ha)⟩)
  have fixed (field : Field (Vec 3)) (cont : ContDiffAt ℝ ∞ (Function.uncurry field) (logq,label)) :
      ContinuousWithinAt (field logq) domain label := (cont.continuousAt.comp (f := fun arg : ℝ => (logq,arg)) coord.continuousAt).continuousWithinAt
  have smoothRows := fun band => (cap band).1
  have centerCont := fixed (sectionSlice sectionMap) (FoldedEndpointAngularFrame.log_slice tube smoothRows buffer logq full).1
  have normalCont := fixed (sliceNormal (sectionSlice sectionMap)) (FoldedEndpointAngularFrame.log_normal tube smoothRows buffer logq full).1
  have angular : ContinuousWithinAt (fun arg => parallelSlice (sectionSlice sectionMap) logq arg (height logq arg)) domain label :=
    ((Real.continuous_cos.continuousAt.comp_continuousWithinAt amp).smul centerCont).add
      ((Real.continuous_sin.continuousAt.comp_continuousWithinAt amp).smul normalCont)
  have pc : ContinuousWithinAt path domain label := by
    simp only [path,ray_pair,BindingLevelRayDifferential.orbit_eq]
    exact continuousWithinAt_const.prodMk
      ((BindingLevelRayDifferential.meridianEmbedding 1).continuous.continuousAt.comp_continuousWithinAt angular)
  have : (𝓝[domain] label).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (by
    rw [show domain = Ioo (0 : ℝ) (Real.pi/6) from rfl,closure_Ioo (by linarith [Real.pi_pos] : (0:ℝ) ≠ Real.pi/6)]
    exact valid)
  change mean (path label) = prescribed (path label)
  apply tendsto_nhds_unique_of_eventuallyEq (mc.comp_continuousWithinAt pc) (forceCont.continuousAt.comp_continuousWithinAt pc)
  filter_upwards [self_mem_nhdsWithin] with arg mem
  simpa only [mean,path,ray_pair,timeAt,sectionMap,Function.comp_apply] using regular logq arg mem

private def punctured (graph : LevelGraph 6) : Set (Point 6) := {point | point ∈ graph.tube ∧ point.1 ≠ 0}

private theorem time_law {param : ℝ} {sectionMap : Field (Vec 4)} {height : Field ℝ} {graph : LevelGraph 6}
    (pres : Presentation param sectionMap height graph) : EvenOnUnit (punctured graph) graph.defining := by
  rintro ⟨time,vec⟩ ⟨inside,nonzero⟩ unit
  obtain ⟨logq,label,amplitude,rotation,valid,small,clock,angular⟩ := pres.covers (time,vec) inside unit nonzero
  change vec = _ at angular
  subst vec
  have pos := pres.on_ray logq label valid amplitude small rotation time clock
  have neg := pres.on_ray logq label valid amplitude small rotation (-time) (by simpa only [abs_neg] using clock)
  exact ⟨⟨neg.1,neg_ne_zero.mpr nonzero⟩,neg.2.2.2.trans pos.2.2.2.symm⟩

private theorem drift_odd {param : ℝ} (positive : 0 < param) (time : ℝ) : radialDrift param (-time) = -radialDrift param time := by
  simp [radialDrift,radialVariable,positive.ne',Real.sinh_neg,div_eq_mul_inv]

attribute [local irreducible] ambientForce roundSection sectionSlice orbitRay weightedMean

theorem folded_prescribed_signed_trace_extension : Cartan.Spec.folded_prescribed_signed_trace_extension := by
  intro moving dim dimension param tube rows cap sectionMap buffer force signed axis _ scale height heightCont odd size graph pres prescribed regular
  have positive : 0 < param := by
    have large : (8 : ℝ) ≤ dim := by exact_mod_cast dimension
    exact div_pos (by norm_num) (by linarith : 0 < (dim : ℝ) - 1)
  let mean := weightedMean (radialDrift param) graph.defining
  let sample := fun logq label (rotation : Rotation) => ray param sectionMap logq label (height logq label) rotation
  have nonnegative (logq label : ℝ) (valid : label ∈ Icc (0:ℝ) (Real.pi/6)) (rotation : Rotation) :
      mean (sample logq label rotation) = prescribed (sample logq label rotation) := by
    have base := closed_meridian positive tube cap buffer heightCont size pres
      (FoldedPrescribedForceRaySymmetry.ambient_continuous signed axis scale) regular logq valid
    have move := mean_motion pres positive odd size (rotationMotion param sectionMap rotation) logq (positive_label valid) 1
    simp only [rotationMotion,one_mul,mul_one] at move
    have forceEq : prescribed (sample logq label 1) = prescribed (sample logq label rotation) := by
      dsimp only [sample,prescribed,ray_pair]
      exact FoldedPrescribedForceRaySymmetry.rotated signed axis scale sectionMap (timeAt param logq) logq label (height logq label) 1 rotation
    exact move.trans (base.trans forceEq)
  have positiveSheet (point : Point 6) (mem : point ∈ graph.carrier) (pos : 0 < point.1) : mean point = prescribed point := by
    obtain ⟨logq,label,rotation,valid,rfl⟩ := positive_cover pres mem pos
    by_cases nonneg : 0 ≤ label
    · exact nonnegative logq label ⟨nonneg,valid.2⟩ rotation
    let swap := (reflection_data param moving rows).choose
    let source := rotation * swap⁻¹
    have flipped : -label ∈ Icc (0 : ℝ) (Real.pi/6) := ⟨by linarith,by linarith [valid.1]⟩
    have base := nonnegative logq (-label) flipped source
    have move := mean_motion pres positive odd size (reflectionMotion param moving rows) logq (positive_label flipped) source
    change mean (sample logq (-1 * -label) (source * swap)) = -1 * mean (sample logq (-label) source) at move
    rw [show source * swap = rotation by simp [source],neg_one_mul,neg_neg,neg_one_mul,base] at move
    have flipForce := FoldedPrescribedForceRaySymmetry.reflected signed axis scale moving rows
      (timeAt param logq) logq (-label) (height logq (-label)) rotation source
    rw [neg_neg,← odd logq (-label) (positive_label flipped),neg_neg] at flipForce
    refine move.trans ?_
    simpa only [sample,prescribed,ray_pair,sectionMap] using flipForce.symm
  intro point member nonzero
  rcases lt_or_gt_of_ne nonzero with neg | pos
  · have law := time_law pres
    have inside : point ∈ punctured graph := ⟨member.1,nonzero⟩
    have target := law point inside member.2.1
    have moved : reversal point ∈ graph.carrier := ⟨target.1.1,member.2.1,target.2.trans member.2.2⟩
    have opened : IsOpen (punctured graph) := graph.tube_open.inter (isOpen_ne_fun continuous_fst continuous_const)
    have transport := mean_even opened (graph.smooth_defining.mono fun _ mem => mem.1) law inside member.2.1
      (radialDrift param) (drift_odd positive point.1)
    have atPositive := positiveSheet (reversal point) moved (neg_pos.mpr neg)
    refine transport.symm.trans (atPositive.trans ?_)
    obtain ⟨logq,label,amplitude,rotation,_,_,_,angular⟩ := pres.covers point member.1 member.2.1 nonzero
    change ambientForce axis force scale (-point.1,point.2) = ambientForce axis force scale (point.1,point.2)
    rw [angular]
    exact FoldedPrescribedForceRaySymmetry.reversed signed axis scale sectionMap point.1 logq label amplitude rotation
  · exact positiveSheet point member pos

end Cartan.Proof
