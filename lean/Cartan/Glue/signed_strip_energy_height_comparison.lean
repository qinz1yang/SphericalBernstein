import Cartan.Spec.signed_strip_energy_height_comparison
import Cartan.Spec.radial_strip_buffer_weight_drift
import Cartan.Spec.angular_energy_bracketing_slices
import Cartan.Spec.angular_seam_slice_height
import Cartan.Spec.angular_level_local_maximum_test
import Cartan.Spec.angular_quadratic_contact_trace_bound
import Cartan.Spec.compact_signed_strip_quadratic_comparison
import Cartan.Lib.SignedStripPrintedConstants

namespace Cartan.Glue

open Cartan.AngularCylinder

theorem signed_strip_energy_height_comparison :
    Cartan.Spec.radial_strip_buffer_weight_drift →
    Cartan.Spec.angular_energy_bracketing_slices →
    Cartan.Spec.angular_seam_slice_height →
    Cartan.Spec.angular_level_local_maximum_test →
    Cartan.Spec.angular_quadratic_contact_trace_bound →
    Cartan.Spec.compact_signed_strip_quadratic_comparison →
    Cartan.Spec.signed_strip_energy_height_comparison := by
  intro radial slices seam maximum contact comparison
  intro size dim graph param meridian speed curvature traceSize width divisor energy force
    hparam hspeed hcurvature htrace hwidth hsmall hdivisor henergy hforce hresponse strip budget
    point member core
  let profile := fun label : ℝ × ℝ => graph.distance (label.1, meridian label)
  let buffer := timeStrip param (1 / 3) 12
  obtain ⟨compact, continuous, radialBounds, windows⟩ := radial param hparam
  have window := windows point.1 core width hwidth hsmall
  have regular (time : ℝ) (htime : time ∈ buffer) (angle : ℝ) (ha : angle ∈ angularChamber) :
      ContDiffAt ℝ 1 profile (time, angle) := by
    have htube := (strip.section_points time htime angle ha).1
    have hsmooth : ContDiffAt ℝ 1 graph.distance (time, meridian (time, angle)) :=
      (graph.smooth_distance.contDiffAt (graph.tube_open.mem_nhds htube)).of_le (by decide)
    exact hsmooth.comp₂ contDiffAt_fst (strip.regular time htime angle ha)
  obtain ⟨left, hleft, right, hright, leftEnergy, rightEnergy⟩ :=
    slices param divisor energy point.1 width profile hdivisor henergy hwidth compact continuous
      (fun time ht => (radialBounds time ht).1) window regular budget
  let amplitude := Real.sqrt (2 ^ 18 * divisor / width) * energy
  let boundary := 1 / 2 ^ 41 + 2 * amplitude
  have amp_nonneg : 0 ≤ amplitude := mul_nonneg (Real.sqrt_nonneg _) henergy
  have amp_sq : amplitude ^ 2 = (2 ^ 18 * divisor / width) * energy ^ 2 := by
    dsimp [amplitude]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have inside {time : ℝ} (htime : time ∈ Set.Icc left right) :
      time ∈ Set.Icc (point.1 - width) (point.1 + width) :=
    ⟨hleft.1.trans htime.1, htime.2.trans hright.2⟩
  have ends (pos : Point size) (hp : pos ∈ graph.carrier)
      (hend : pos.1 = left ∨ pos.1 = right) : |graph.distance pos| ≤ boundary := by
    have order := hleft.2.trans hright.1
    have ht : pos.1 ∈ buffer := by
      apply window
      apply inside
      rcases hend with hl | hr
      · rw [hl]
        exact ⟨le_rfl, order⟩
      · rw [hr]
        exact ⟨order, le_rfl⟩
    have sliceEnergy : chamberSliceEnergy profile pos.1 ≤ amplitude ^ 2 := by
      rw [amp_sq]
      rcases hend with hl | hr
      · simpa only [hl] using leftEnergy
      · simpa only [hr] using rightEnergy
    obtain ⟨angle, ha, rep⟩ := strip.representatives pos hp ht
    rw [rep]
    exact seam profile pos.1 amplitude amp_nonneg (regular pos.1 ht) (strip.seam pos.1 ht)
      (strip.wall_lipschitz pos.1 ht) sliceEnergy angle ha
  obtain ⟨centerTrace, quotient, traces⟩ := strip.parallel
  have localBound (pos : Point size) (hp : pos ∈ graph.carrier) (ht : pos.1 ∈ Set.Icc left right)
      (sign scale : ℝ) (hsign : |sign| = 1) (hscale : 0 < scale)
      (hmax : IsLocalMaxOn (stripQuadraticTest graph.distance point.1 sign scale) graph.carrier pos) :
      stripResponse speed curvature width * scale ≤
        (1 + speed) * force + traceSize * |graph.distance pos| := by
    have bounds := inside ht
    have hb := window bounds
    obtain ⟨pairing_pos, slope, speed_bound, hess, mean⟩ := strip.geometry pos hp hb
    have smooth : ContDiffAt ℝ 2 graph.distance pos :=
      (graph.smooth_distance.contDiffAt (graph.tube_open.mem_nhds hp.1)).of_le (by decide)
    have test_smooth : ContDiffAt ℝ 2 (stripQuadraticTest graph.distance point.1 sign scale) pos :=
      (contDiffAt_const.mul smooth).add
        (contDiffAt_const.mul ((contDiffAt_fst.sub contDiffAt_const).pow 2))
    obtain ⟨critical, nonpos⟩ := maximum size dim graph _ (radialDrift param) pos hp
      pairing_pos test_smooth hmax
    have within_width : |pos.1 - point.1| ≤ width := abs_le.mpr
      ⟨by linarith only [bounds.1], by linarith only [bounds.2]⟩
    have test_bound := contact size dim graph pos (radialDrift param) speed curvature force point.1
      width sign scale hp pairing_pos slope speed_bound hess mean (radialBounds pos.1 hb).2 hspeed
      hcurvature hforce within_width hsign hscale critical nonpos
    obtain ⟨center_bound, quotient_bound, trace_eq⟩ := traces pos hp hb
    have parallel_bound : |parallelTrace (radialDrift param) graph.distance pos| ≤
        force + |graph.distance pos| * traceSize := by
      rw [trace_eq]
      exact (abs_add_le ..).trans (add_le_add center_bound (by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left quotient_bound (abs_nonneg _)))
    linarith only [test_bound, parallel_bound]
  have bound := comparison size graph buffer point.1 width left right boundary
    (stripResponse speed curvature width) ((1 + speed) * force) traceSize hwidth
    (by dsimp [boundary]; positivity) (mul_nonneg (by linarith) hforce.1) htrace hresponse
    strip.closed_slab window hleft hright ends localBound point member ⟨hleft.2, hright.1⟩
  have adjustable : |graph.distance point| ≤
      stripHeight speed curvature traceSize width divisor energy force := by
    simpa only [stripHeight, boundary, amplitude, mul_assoc] using bound
  refine ⟨adjustable, ?_⟩
  intro speed_hi curvature_hi trace_hi width_eq divisor_hi
  subst width
  exact adjustable.trans (stripHeight_le_printed hspeed speed_hi curvature_hi trace_hi divisor_hi
    henergy hforce.1)

end Cartan.Glue
