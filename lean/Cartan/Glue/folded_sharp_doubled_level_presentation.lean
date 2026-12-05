import Cartan.Spec.folded_sharp_doubled_level_presentation
import Cartan.Spec.folded_doubled_forward_orbit_rays
import Cartan.Spec.folded_doubled_inverse_ray_coordinates
import Cartan.Spec.folded_closed_gate_lipschitz_orbit_height
import Cartan.Spec.folded_embedded_orbit_height_smooth
import Cartan.Spec.folded_doubled_ray_sample_closure
import Cartan.Spec.angular_radial_drift_off_zero_and_residue
import Cartan.Proof.cartan_folded_smoothed_slice_buffer
import Cartan.Lib.FoldedEndpointAngularFrame

namespace Cartan.Glue

open AngularCylinder Folded FoldedCenterPreparation FoldedDoubledRayAtlas FoldedSharpLevelCoordinates
open SharpContinuation Set
open scoped ContDiff

private theorem logq_at_signed_time {param time : ℝ} (positive : 0 < param) (nonzero : time ≠ 0) :
    ∃ logq, |time| = stripTime param (Real.exp logq) := by
  have root := Real.sqrt_pos.mpr positive
  have sine := Real.sinh_pos_iff.mpr (abs_pos.mpr nonzero)
  refine ⟨Real.log (√param * Real.sinh |time|), ?_⟩
  have divide : √param * Real.sinh |time| / √param = Real.sinh |time| := by field_simp
  simp [Real.exp_log (mul_pos root sine), stripTime, positive.ne', divide]

private theorem meridian_derivative (points : Field (Vec 3)) (height : Field ℝ) (site : ℝ × ℝ)
    (domain : Set (ℝ × ℝ)) (position : ContDiffAt ℝ ∞ (Function.uncurry points) site)
    (normal : ContDiffAt ℝ ∞ (Function.uncurry (sliceNormal points)) site)
    (offset : ContDiffWithinAt ℝ ∞ (Function.uncurry height) domain site) :
    DifferentiableWithinAt ℝ (fun pair : ℝ × ℝ => parallelSlice points pair.1 pair.2 (height pair.1 pair.2)) domain site := by
  have combined := (offset.cos.smul position.contDiffWithinAt).add (offset.sin.smul normal.contDiffWithinAt)
  exact combined.differentiableWithinAt (by simp)

set_option maxHeartbeats 800000 in
theorem folded_sharp_doubled_level_presentation :
    Cartan.Spec.folded_doubled_forward_orbit_rays →
    Cartan.Spec.folded_doubled_inverse_ray_coordinates →
    Cartan.Spec.folded_closed_gate_lipschitz_orbit_height →
    Cartan.Spec.folded_embedded_orbit_height_smooth →
    Cartan.Spec.folded_doubled_ray_sample_closure →
    Cartan.Spec.angular_radial_drift_off_zero_and_residue →
    Cartan.Spec.folded_sharp_doubled_level_presentation := by
  intro forwardExists inverseExists liftExists liftRegular sampleClosure drift moving dim lower param tube _
  have positive : 0 < param := by
    have large : (1 : ℝ) < (dim : ℝ) := by exact_mod_cast (show 1 < dim by omega)
    exact div_pos (by norm_num) (sub_pos.mpr large)
  obtain ⟨cutoff, cutoffPos, prepare⟩ := Cartan.Proof.cartan_folded_smoothed_slice_buffer moving dim lower tube
  refine ⟨cutoff, cutoffPos, ?_⟩
  intro rows force ready sectionMap
  have cap : SmoothCapRows (fittedRows moving param) rows := fun band =>
    ⟨(ready.1 band).1, (ready.1 band).2.1⟩
  have buffer := prepare rows cap (fun band => (ready.1 band).2.2)
  obtain ⟨ray, forward⟩ := forwardExists moving param positive tube rows cap buffer
  obtain ⟨chart⟩ := inverseExists moving param positive tube rows cap buffer ray forward
  intro time inTime surface height solution gate
  obtain ⟨lift, values, lip⟩ := liftExists moving dim lower tube rows cap buffer force time inTime surface height solution gate
  have smooth := liftRegular moving dim lower tube rows cap buffer ray forward chart force time inTime surface height solution gate lift values lip
  let graph : LevelGraph 6 := {
    tube := chart.tube
    tube_open := chart.tube_open
    distance := chart.distance
    defining := fun point => chart.distance point - lift (chart.foot point)
    smooth_distance := chart.smooth_distance
    smooth_defining := chart.smooth_distance.sub (smooth.comp chart.smooth_foot chart.foot_mem)
    angular_unit := chart.angular_unit }
  obtain ⟨away, residue⟩ := drift param positive
  refine ⟨graph, ⟨chart.normalize, ?_, ?_, ?_, ?_⟩,
    ⟨away, Or.inr ⟨⟨3 / param, by positivity, residue⟩, ?_⟩⟩⟩
  · intro logq label inLabel amplitude band rotation signedTime clock
    obtain ⟨inside, unit, distance, foot⟩ := chart.reads signedTime label inLabel rotation amplitude band
    have value : lift (signedTime, sourceDirection rotation label) = height logq label := by
      simpa only [one_smul] using values.regular logq label inLabel rotation signedTime clock 1 zero_lt_one
    dsimp only [graph]
    rw [← forward.regular logq label inLabel rotation signedTime clock amplitude band]
    exact ⟨inside, unit, distance, by rw [distance, foot, value]⟩
  · intro point inside unit nonzero
    obtain ⟨label, inLabel, rotation, amplitude, band, angular⟩ := chart.covers point inside unit
    obtain ⟨logq, clock⟩ := logq_at_signed_time positive nonzero
    exact ⟨logq, label, amplitude, rotation, inLabel, band, clock,
      angular.trans (forward.regular logq label inLabel rotation point.1 clock amplitude band)⟩
  · change {point : Point 6 | point ∈ chart.tube ∧ ‖point.2‖ = 1 ∧ chart.distance point - lift (chart.foot point) = 0} =
      closure (samples param sectionMap height)
    simpa only [sub_eq_zero] using sampleClosure param positive sectionMap ray forward chart height lift values smooth.continuousOn gate.1
  · rintro ⟨logq, label⟩ inside
    have interior : label ∈ Ioo (0 : ℝ) (Real.pi / 6) := inside.2
    have signed : label ∈ labels := ⟨by linarith [Real.pi_pos, interior.1], interior.2.le⟩
    have position := (FoldedEndpointAngularFrame.log_slice tube (fun band => (cap band).1) buffer logq signed).1
    have normal := (FoldedEndpointAngularFrame.log_normal tube (fun band => (cap band).1) buffer logq signed).1
    have offset := solution.smoothHeight (logq, label) inside
    exact meridian_derivative (sectionSlice sectionMap) height (logq, label) _ position normal offset
  · intro point inside
    obtain ⟨member, distance, foot⟩ := chart.reflect point inside
    refine ⟨member, distance, ?_⟩
    change chart.distance (reflectTime point) - lift (chart.foot (reflectTime point)) = chart.distance point - lift (chart.foot point)
    rw [distance, foot, values.even]

end Cartan.Glue
