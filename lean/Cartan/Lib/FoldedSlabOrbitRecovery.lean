import Cartan.Lib.FoldedSlabMeridianDistance
import Cartan.Lib.FoldedSlabScaledDistance
import Cartan.Lib.FoldedSlabSpectralDistance

noncomputable section

open Set

namespace Cartan.FoldedSlabOrbitRecovery

open Folded FoldedCenterPreparation FoldedSlabRayCoordinates FoldedSquareTube FoldedSlabSpectralDistance
open FoldedBindingDisk (Rotation)

abbrev angular (sectionMap : Field (Vec 4)) (time : ℝ) := strip (sectionSlice sectionMap) time

theorem angular_estimate {moving : MovingData} {param : ℝ} (tube : BufferedTube moving param)
    {rows : BandRows} (cap : SmoothCapRows (fittedRows moving param) rows)
    (buffer : SectionBuffer (roundSection moving rows)) (time : ℝ) {anchor : ℝ × ℝ}
    (member : anchor ∈ rectangle) :
    let sample := angular (roundSection moving rows) time
    ∃ bound : ℝ, 0 ≤ bound ∧ ∀ other ∈ rectangle, ∀ left right : Rotation,
      let chord := dist (place left (sample anchor)) (place right (sample other))
      dist (matrixDirection anchor.1 left) (matrixDirection other.1 right) ≤ bound * chord ∧
        dist anchor.2 other.2 ≤ bound * chord := by
  intro sample
  obtain ⟨localBound, localNonneg, control⟩ := FoldedSlabMeridianDistance.centered tube cap buffer time member
  obtain ⟨lower, positive, stretch⟩ := FoldedInteriorAngularChart.stretch_at_time buffer
  have gaps (pair : ℝ × ℝ) (inside : pair ∈ rectangle) := (stretch time pair.1 pair.2 inside.1 (abs_le.mpr inside.2)).2
  have ordered (pair : ℝ × ℝ) (inside : pair ∈ rectangle) (index : Fin 3) : 0 ≤ sliceGap (sample pair) index :=
    (mul_nonneg positive.le (FoldedBufferSampleRecovery.source_gap_nonneg inside.1 index)).trans (gaps pair inside index)
  have inverseNonneg := inv_nonneg.mpr positive.le
  refine ⟨2 * lower⁻¹ + 2 * localBound, by positivity, ?_⟩
  intro other inside left right chord
  have canonical : dist (sample anchor) (sample other) ≤ chord :=
    ordered_distance (ordered anchor member) (ordered other inside) left right
  have localControl : dist anchor other ≤ localBound * dist (sample anchor) (sample other) := by
    rw [dist_comm anchor other, dist_comm (sample anchor) (sample other)]
    exact control other inside
  have pairBound := localControl.trans (mul_le_mul_of_nonneg_left canonical localNonneg)
  have leftBound : dist anchor.1 other.1 ≤ dist anchor other := by rw [Prod.dist_eq]; exact le_max_left ..
  have rightBound : dist anchor.2 other.2 ≤ dist anchor other := by rw [Prod.dist_eq]; exact le_max_right ..
  constructor
  · have fixed := fixed_distance member.1 positive (gaps anchor member) left right
    have targetTriangle := dist_triangle (place left (sample anchor)) (place right (sample other)) (place right (sample anchor))
    rw [same_frame, dist_comm (sample other) (sample anchor)] at targetTriangle
    have doubled : dist (place left (sample anchor)) (place right (sample anchor)) ≤ 2 * chord := by
      linarith only [targetTriangle,canonical]
    have orbitBound := fixed.trans (mul_le_mul_of_nonneg_left doubled inverseNonneg)
    have sectionBound := direction_distance right anchor.1 other.1
    have triangle := dist_triangle (matrixDirection anchor.1 left) (matrixDirection anchor.1 right)
      (matrixDirection other.1 right)
    linarith only [orbitBound,sectionBound,triangle,leftBound,pairBound]
  · exact (rightBound.trans pairBound).trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)

abbrev Fiber := Vec 5 × ℝ

def fiberDomain : Set Fiber := {pair | pair.1 ≠ 0 ∧ pair.2 ∈ Ioo (-(1 / 2 ^ 22)) (1 / 2 ^ 22)}

abbrev atTime (time : ℝ) (pair : Fiber) : Source := ((time,pair.1),pair.2)

abbrev spatial (forward : Source → AngularCylinder.Point 6) (time : ℝ) (pair : Fiber) :=
  (forward (atTime time pair)).2

theorem presented_value {param time : ℝ} {sectionMap : Field (Vec 4)} {forward : Source → AngularCylinder.Point 6}
    (rays : RayValues param sectionMap forward) (radial : Real.exp time ∈ Ioo (1 / 4) 13)
    {pair : Fiber} (inside : pair ∈ fiberDomain) :
    ∃ label ∈ SharpContinuation.labels, ∃ rotation : Rotation,
      let unit := place rotation (angular sectionMap time (label,pair.2))
      pair.1 = ‖pair.1‖ • matrixDirection label rotation ∧ ‖unit‖ = 1 ∧
        forward (atTime time pair) = (FoldedCoreSlab.timeAt param time, ‖pair.1‖ • unit) := by
  obtain ⟨label, valid, rotation, eq⟩ := presentation inside.1
  have value := rays time radial label valid pair.2 (abs_lt.mpr inside.2) rotation
  have scaled := value.2 ‖pair.1‖ (norm_pos_iff.mpr inside.1)
  rw [← eq] at scaled
  exact ⟨label,valid,rotation,eq,value.1,scaled⟩

theorem fiber_estimate {moving : MovingData} {param : ℝ} (tube : BufferedTube moving param)
    {rows : BandRows} (cap : SmoothCapRows (fittedRows moving param) rows)
    (buffer : SectionBuffer (roundSection moving rows)) {forward : Source → AngularCylinder.Point 6}
    (rays : RayValues param (roundSection moving rows) forward) {time : ℝ}
    (radial : Real.exp time ∈ Ioo (1 / 4) 13) {anchor : Fiber} (member : anchor ∈ fiberDomain) :
    ∃ bound : ℝ, ∀ other ∈ fiberDomain,
      dist anchor other ≤ bound * dist (spatial forward time anchor) (spatial forward time other) := by
  obtain ⟨label, valid, left, sourceEq, leftUnit, leftEq⟩ := presented_value rays radial member
  have enlarge {offset : ℝ} (small : offset ∈ Ioo (-(1 / 2 ^ 22)) (1 / 2 ^ 22)) : offset ∈ heights :=
    abs_le.mp ((abs_lt.mpr small).le.trans (by norm_num))
  obtain ⟨factor, nonneg, compare⟩ := angular_estimate tube cap buffer time
    (anchor := (label,anchor.2)) ⟨valid,enlarge member.2⟩
  let radius := ‖anchor.1‖
  have radiusPos : 0 < radius := norm_pos_iff.mpr member.1
  refine ⟨max (2 * factor + 1) (factor * (2 / radius)), ?_⟩
  intro other inside
  obtain ⟨second, nextValid, right, otherEq, rightUnit, rightEq⟩ := presented_value rays radial inside
  obtain ⟨directions,offsets⟩ := compare (second,other.2) ⟨nextValid,enlarge inside.2⟩ left right
  obtain ⟨matrices,angles⟩ := FoldedSlabScaledDistance.compare (norm_pos_iff.mpr inside.1) radiusPos nonneg
    (unit_direction second right) leftUnit rightUnit directions
  have matrixBound : dist anchor.1 other.1 ≤ (2 * factor + 1) * dist (spatial forward time anchor) (spatial forward time other) := by
    change _ ≤ _ * dist (forward (atTime time anchor)).2 (forward (atTime time other)).2
    rw [leftEq,rightEq]
    calc
      dist anchor.1 other.1 = dist (radius • matrixDirection label left) (‖other.1‖ • matrixDirection second right) :=
        congrArg₂ dist sourceEq otherEq
      _ ≤ _ := matrices
  have angleBound : dist anchor.2 other.2 ≤ (factor * (2 / radius)) * dist (spatial forward time anchor) (spatial forward time other) := by
    change _ ≤ _ * dist (forward (atTime time anchor)).2 (forward (atTime time other)).2
    rw [leftEq,rightEq,mul_assoc]
    exact offsets.trans (mul_le_mul_of_nonneg_left angles nonneg)
  rw [Prod.dist_eq]
  exact max_le (matrixBound.trans (mul_le_mul_of_nonneg_right (le_max_left ..) dist_nonneg))
    (angleBound.trans (mul_le_mul_of_nonneg_right (le_max_right ..) dist_nonneg))

end Cartan.FoldedSlabOrbitRecovery
