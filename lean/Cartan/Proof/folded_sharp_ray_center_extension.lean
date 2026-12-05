import Cartan.Spec.folded_sharp_ray_center_extension
import Cartan.Proof.cartan_folded_smoothed_slice_buffer
import Cartan.Proof.folded_doubled_forward_orbit_rays
import Cartan.Proof.folded_doubled_inverse_ray_coordinates
import Cartan.Proof.folded_doubled_ray_sample_closure
import Cartan.Lib.FoldedEndpointAngularFrame
import Cartan.Lib.FoldedPresentedRayFoot
import Cartan.Lib.EvenCylinderDriftTrace
import Cartan.Lib.UnitCylinderTraceCongruence

noncomputable section

open Set
open scoped ContDiff

namespace Cartan.Proof

open AngularCylinder Folded FoldedCenterPreparation FoldedSharpLevelCoordinates FoldedDoubledRayAtlas

private theorem orbit_unit_of_meridian {sectionMap : Field (Vec 4)} (logq label : ℝ)
    (rotation : FoldedBindingDisk.Rotation) (angle : ℝ)
    (good : ‖parallelSlice (sectionSlice sectionMap) logq label angle‖ = 1) :
    ‖orbitRay sectionMap rotation logq label angle‖ = 1 := by
  rw [BindingLevelRayDifferential.orbit_eq sectionMap rotation logq label angle]
  exact ((BindingLevelRayDifferential.meridianEmbedding rotation).norm_map _).trans good

private theorem center_distance_trace {param : ℝ} {sectionMap : Field (Vec 4)} {ray : RayMap}
    (forward : Forward param sectionMap ray) (chart : Coordinates ray) {height : Field ℝ}
    {graph : LevelGraph 6} (pres : Presentation param sectionMap height graph) {point : Point 6}
    (inside : point ∈ graph.tube) (inChart : point ∈ chart.tube) (unit : ‖point.2‖ = 1) (off : point.1 ≠ 0) :
    parallelTrace (radialDrift param) chart.distance point = parallelTrace (radialDrift param) graph.distance point := by
  let domain := chart.tube ∩ graph.tube ∩ {site : Point 6 | site.1 ≠ 0}
  have opened : IsOpen domain := (chart.tube_open.inter graph.tube_open).inter
    (isOpen_ne_fun continuous_fst continuous_const)
  apply UnitCylinderTraceCongruence.parallelTrace_eq opened
    (chart.smooth_distance.mono (fun _ member => member.1.1))
    (graph.smooth_distance.mono (fun _ member => member.1.2)) _ _ ⟨⟨inChart, inside⟩, off⟩ unit
  intro site member siteUnit
  obtain ⟨logq, label, angle, rotation, valid, small, clock, pos⟩ :=
    pres.covers site member.1.2 siteUnit member.2
  have atRay : site = (site.1, orbitRay sectionMap rotation logq label angle) := Prod.ext rfl pos
  have direct := (pres.on_ray logq label valid angle small rotation site.1 clock).2.2.1
  have canonical := (chart.reads site.1 label valid rotation angle small).2.2.1
  rw [forward.regular logq label valid rotation site.1 clock angle small] at canonical
  exact (congrArg chart.distance atRay).trans (canonical.trans (direct.symm.trans (congrArg graph.distance atRay.symm)))

private theorem extension_in_atlas {param : ℝ} {sectionMap : Field (Vec 4)} {ray : RayMap}
    (positive : 0 < param) (forward : Forward param sectionMap ray) (chart : Coordinates ray)
    {height : Field ℝ} {graph : LevelGraph 6} (pres : Presentation param sectionMap height graph)
    (turnUnit : ∀ logq label, label ∈ SharpContinuation.labels → ∀ (rotation : FoldedBindingDisk.Rotation) angle,
      ‖orbitRay sectionMap rotation logq label angle‖ = 1) :
    ∃ center, ContDiffOn ℝ 1 center graph.tube ∧ FoldedSharpParallelRayLaws.CenterOnRays param sectionMap graph center := by
  have zeroValues : HeightValues param (fun _ _ => 0) (fun _ => 0) :=
    ⟨fun _ => rfl, fun _ _ _ _ _ _ _ _ => rfl⟩
  have closedCenter := folded_doubled_ray_sample_closure param positive sectionMap ray forward chart
    (fun _ _ => 0) (fun _ => 0) zeroValues continuousOn_const (by intros; norm_num)
  have footIn (point : Point 6) (member : point ∈ graph.tube) :
      FoldedPresentedRayFoot.foot graph point ∈ chart.tube ∧ ‖(FoldedPresentedRayFoot.foot graph point).2‖ = 1 := by
    have limit := FoldedPresentedRayFoot.foot_mem_closed_center pres turnUnit member
    rw [← closedCenter] at limit
    exact ⟨limit.1, limit.2.1⟩
  have regular (point : Point 6) (member : point ∈ chart.tube) (unit : ‖point.2‖ = 1) :
      length (grad chart.distance point) ≠ 0 := by
    have bound := angular_le_length (grad chart.distance point)
    rw [chart.angular_unit point member unit] at bound
    exact (zero_lt_one.trans_le bound).ne'
  let center := EvenCylinderDriftTrace.trace param chart.distance ∘ FoldedPresentedRayFoot.foot graph
  refine ⟨center, ?_, ?_⟩
  · intro point member
    obtain ⟨inside, unit⟩ := footIn point member
    have smooth := EvenCylinderDriftTrace.trace_smoothAt positive chart.tube_open chart.smooth_distance
      (fun site hs => (chart.reflect site hs).2.1) inside (regular _ inside unit)
    exact ((smooth.comp point (FoldedPresentedRayFoot.foot_smooth pres member)).of_le (by simp)).contDiffWithinAt
  · intro logq label valid angle small rotation time clock
    have zeroSmall : |(0 : ℝ)| < 1 / 2 ^ 22 := by norm_num
    have zeroRay := pres.on_ray logq label valid 0 zeroSmall rotation time clock
    have inChart := (chart.reads time label valid rotation 0 zeroSmall).1
    rw [forward.regular logq label valid rotation time clock 0 zeroSmall] at inChart
    have off : time ≠ 0 := abs_pos.mp (by
      rw [clock, stripTime, ite_eq_right positive.ne', Real.arsinh_pos_iff]
      positivity)
    unfold center Function.comp
    rw [FoldedPresentedRayFoot.foot_on_ray pres logq valid small rotation clock (turnUnit logq label valid rotation _)]
    rw [EvenCylinderDriftTrace.trace_off_face positive (point := (time, _)) off (regular _ inChart zeroRay.2.1)]
    exact center_distance_trace forward chart pres zeroRay.1 inChart zeroRay.2.1 off

theorem folded_sharp_ray_center_extension : Cartan.Spec.folded_sharp_ray_center_extension := by
  intro moving dim lower param buffered _
  have positive : 0 < param := by
    have large : (1 : ℝ) < (dim : ℝ) := by exact_mod_cast (show 1 < dim by omega)
    exact div_pos (by norm_num) (sub_pos.mpr large)
  obtain ⟨cutoff, cutoffPos, prepare⟩ := cartan_folded_smoothed_slice_buffer moving dim lower buffered
  refine ⟨cutoff, cutoffPos, ?_⟩
  intro rows force ready sectionMap height graph pres
  have cap : SmoothCapRows (fittedRows moving param) rows := fun band =>
    ⟨(ready.1 band).1, (ready.1 band).2.1⟩
  have buffer := prepare rows cap (fun band => (ready.1 band).2.2)
  obtain ⟨ray, forward⟩ := folded_doubled_forward_orbit_rays moving param positive buffered rows cap buffer
  obtain ⟨chart⟩ := folded_doubled_inverse_ray_coordinates moving param positive buffered rows cap buffer ray forward
  apply extension_in_atlas (sectionMap := sectionMap) positive forward chart pres
  intro logq label valid rotation angle
  dsimp only [sectionMap]
  exact orbit_unit_of_meridian logq label rotation angle
    (FoldedEndpointAngularFrame.parallel_unit (data := moving) (param := param) (rows := rows)
      buffered (fun band => (cap band).1) buffer logq valid angle)

end Cartan.Proof
