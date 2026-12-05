import Cartan.Lib.FoldedSignedParallelTraceValue
import Cartan.Lib.SlabRaySeam
import Cartan.Lib.CylinderAntipodalTrace
import Cartan.Lib.UnitCylinderTraceCongruence

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Cartan.SharpRegularCenterSymmetry

open Folded FoldedCoreSlab FoldedCenterPreparation AngularCylinder FoldedSharpLevelCoordinates
open FoldedSignedTraceRayGradient CylinderAntipodalTrace

set_option maxHeartbeats 1600000
set_option maxRecDepth 3000

attribute [local irreducible] roundSection sectionSlice sectionBeta parallelSlice

theorem time_eq {moving : MovingData} {param : ℝ} {rows : BandRows} (positive : 0 < param)
    (tube : BufferedTube moving param) (smoothRows : ∀ band, ContDiff ℝ ∞ (rows band))
    (buffer : SectionBuffer (roundSection moving rows)) {height : Field ℝ} {graph : LevelGraph 6}
    (pres : Presentation param (roundSection moving rows) height graph) (logq label : ℝ)
    (inside : label ∈ FoldedSignedTraceRegularFrame.interior) (rotation : FoldedBindingDisk.Rotation)
    (time : ℝ) (clock : |time| = stripTime param (Real.exp logq)) :
    parallelTrace (radialDrift param) graph.distance (time, orbitRay (roundSection moving rows) rotation logq label 0) =
      parallelTrace (radialDrift param) graph.distance (ray param (roundSection moving rows) logq label 0 rotation) := by
  by_cases nonneg : 0 ≤ time
  · have eq : time = timeAt param logq := (abs_of_nonneg nonneg).symm.trans clock
    rw [eq]; rfl
  · have eq : time = -(timeAt param logq) := by
      simpa only [abs_of_neg (lt_of_not_ge nonneg), neg_neg, timeAt] using congrArg Neg.neg clock
    have frames := fun xx arg (valid : arg ∈ FoldedSignedTraceRegularFrame.interior) =>
      FoldedSignedTraceRegularFrame.frame_at tube smoothRows buffer xx valid
    have negSheet := FoldedSignedParallelTraceValue.at_offset pres positive (sheet := -1) (Or.inr rfl)
      buffer frames (time := logq) inside (angle := 0) (by norm_num) rotation
    have posSheet := FoldedSignedParallelTraceValue.at_offset pres positive (sheet := 1) (Or.inl rfl)
      buffer frames (time := logq) inside (angle := 0) (by norm_num) rotation
    have driftNeg (value : ℝ) : radialDrift param (-value) = -radialDrift param value := by
      simp [radialDrift, radialVariable, positive.ne', mul_neg, neg_mul, div_neg]
    simp only [signedSite, neg_one_mul, one_mul, driftNeg, neg_mul_neg] at negSheet posSheet
    rw [eq]
    exact negSheet.trans posSheet.symm

theorem reflected_zero {moving : MovingData} {param : ℝ} {rows : BandRows} (positive : 0 < param)
    {height : Field ℝ} {graph : LevelGraph 6} (pres : Presentation param (roundSection moving rows) height graph)
    (logq label : ℝ) (valid : label ∈ SharpContinuation.labels) (rotation : FoldedBindingDisk.Rotation) :
    ∃ other : FoldedBindingDisk.Rotation,
      |parallelTrace (radialDrift param) graph.distance (ray param (roundSection moving rows) logq (-label) 0 rotation)| =
        |parallelTrace (radialDrift param) graph.distance (ray param (roundSection moving rows) logq label 0 other)| := by
  let sectionMap := roundSection moving rows
  let region := graph.tube ∩ {point : Point 6 | point.1 ≠ 0}
  let samples := {point : Point 6 | point ∈ region ∧ ‖point.2‖ = 1}
  have opened : IsOpen region := graph.tube_open.inter (isOpen_ne_fun continuous_fst continuous_const)
  have detect : DeterminesDifferentials samples := by
    intro point member field diff zero velocity tangentAt
    have equality := UnitCylinderTraceCongruence.tangent_derivative_eq (second := fun _ => (0 : ℝ))
      opened member.1 member.2 tangentAt diff (differentiableAt_const 0)
      (fun site inside unit => zero site ⟨inside, unit⟩)
    simpa using equality
  obtain ⟨swap, reorder⟩ := SlabRaySeam.signed_ray_reorder moving rows param
  have turn (xx zz aa : ℝ) (rot : FoldedBindingDisk.Rotation) :
      orbitRay sectionMap (rot * swap) xx (-zz) (-aa) = -orbitRay sectionMap rot xx zz aa :=
    congrArg Prod.snd (reorder xx zz aa rot)
  have reflected (point : Point 6) (member : point ∈ samples) :
      antipode point ∈ graph.tube ∧ graph.distance (antipode point) = -graph.distance point := by
    obtain ⟨xx, zz, aa, rot, labelOk, small, clock, location⟩ := pres.covers point member.1.1 member.2 member.1.2
    have negLabel : -zz ∈ SharpContinuation.labels := ⟨by linarith [labelOk.2], by linarith [labelOk.1]⟩
    have first := pres.on_ray xx zz labelOk aa small rot point.1 clock
    have second := pres.on_ray xx (-zz) negLabel (-aa) (by simpa using small) (rot * swap) point.1 clock
    have site : (point.1, orbitRay sectionMap rot xx zz aa) = point := Prod.ext rfl location.symm
    have partner : (point.1, orbitRay sectionMap (rot * swap) xx (-zz) (-aa)) = antipode point :=
      Prod.ext rfl ((turn xx zz aa rot).trans (congrArg Neg.neg location.symm))
    exact ⟨partner ▸ second.1, (congrArg graph.distance partner.symm).trans
      (second.2.2.1.trans (congrArg Neg.neg ((congrArg graph.distance site.symm).trans first.2.2.1).symm))⟩
  let other := rotation * swap⁻¹
  let pos := ray param sectionMap logq label 0 other
  have clockPos := FoldedLevelRayCalculus.clock_pos positive logq
  have facts := pres.on_ray logq label valid 0 (by norm_num) other (timeAt param logq) (abs_of_pos clockPos)
  have member : pos ∈ samples := ⟨⟨facts.1, clockPos.ne'⟩, facts.2.1⟩
  have odd := odd_parallelTrace detect (fun _ mem => mem.2)
    (fun point mem => ⟨graph.smooth_distance.contDiffAt (graph.tube_open.mem_nhds mem.1.1),
      graph.smooth_distance.contDiffAt (graph.tube_open.mem_nhds (reflected point mem).1)⟩)
    (fun point mem => (reflected point mem).2) (radialDrift param) member
  have swapBack : other * swap = rotation := by simp [other, mul_assoc]
  have antipodal : ray param sectionMap logq (-label) 0 rotation = antipode pos := by
    change ray param (roundSection moving rows) logq (-label) 0 rotation =
      (timeAt param logq, -(ray param (roundSection moving rows) logq label 0 other).2)
    simpa only [neg_zero, swapBack] using reorder logq label 0 other
  refine ⟨other, ?_⟩
  rw [antipodal, odd, abs_neg]

end Cartan.SharpRegularCenterSymmetry
