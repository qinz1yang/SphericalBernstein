import Cartan.Lib.FoldedSlabOrbitRecovery

noncomputable section

open Set Filter Metric Topology
open scoped ContDiff

namespace Cartan.FoldedSignedOrbitDistance

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

open Folded FoldedCenterPreparation FoldedSquareTube FoldedSignedAxialSlice FoldedSignedParallelCoordinates
  FoldedCompactChartRecovery FoldedSlabSpectralDistance FoldedSlabRayCoordinates

theorem meridian_bound {moving : MovingData} {param : ℝ} {rows : BandRows} (tube : BufferedTube moving param)
    (cap : SmoothCapRows (fittedRows moving param) rows) (buffer : SectionBuffer (roundSection moving rows))
    {axis : ℝ} (small : |axis| < 1) {anchor : ℝ × ℝ} (member : anchor ∈ rectangle) :
    let sample := strip (signedAngular moving rows) axis
    ∃ bound : ℝ, 0 ≤ bound ∧ ∀ other ∈ rectangle, dist other anchor ≤ bound * dist (sample other) (sample anchor) := by
  intro sample
  let mapping := chart (signedAngular moving rows)
  have valid (pair : ℝ × ℝ) (hp : pair ∈ rectangle) : (axis,pair) ∈ compactDomain |axis| :=
    ⟨⟨neg_abs_le _, le_abs_self _⟩,hp⟩
  obtain ⟨recover,region,near,regionOpen,regular,reads⟩ := recover_signed_chamber tube rows cap buffer small (valid anchor member)
  have atBase := regular.contDiffAt (regionOpen.mem_nhds (mem_of_mem_nhds near))
  obtain ⟨lip,window,neighborhood,estimate⟩ := (atBase.hasStrictFDerivAt (by simp)).exists_lipschitzOnWith
  obtain ⟨radius,positive,ballSub⟩ := Metric.mem_nhds_iff.mp (inter_mem near neighborhood)
  have baseIn := ballSub (Metric.mem_ball_self positive)
  obtain ⟨diameter,diameterBound⟩ := Metric.isBounded_iff.mp
    (show IsCompact rectangle from isCompact_Icc.prod isCompact_Icc).isBounded
  have diameterNonneg := dist_nonneg.trans (diameterBound member member)
  refine ⟨max (lip : ℝ) (diameter / radius), lip.coe_nonneg.trans (le_max_left ..), ?_⟩
  intro other inside
  have sameDist : dist (mapping (axis,other)) (mapping (axis,anchor)) = dist (sample other) (sample anchor) := by
    simp only [mapping,chart,sample,strip,dist_prod_same_left]
  by_cases close : dist (sample other) (sample anchor) < radius
  · have otherIn := ballSub (show mapping (axis,other) ∈ Metric.ball (mapping (axis,anchor)) radius from sameDist.trans_lt close)
    have control := estimate.dist_le_mul _ otherIn.2 _ baseIn.2
    rw [reads _ (valid other inside) otherIn.1, reads _ (valid anchor member) baseIn.1, dist_prod_same_left, sameDist] at control
    exact control.trans (mul_le_mul_of_nonneg_right (le_max_left ..) dist_nonneg)
  · have large := mul_le_mul_of_nonneg_left (le_of_not_gt close) (div_nonneg diameterNonneg positive.le)
    rw [div_mul_cancel₀ _ positive.ne'] at large
    exact (diameterBound inside member).trans (large.trans (mul_le_mul_of_nonneg_right (le_max_right ..) dist_nonneg))

theorem orbit_bound {moving : MovingData} {param : ℝ} {rows : BandRows} (tube : BufferedTube moving param)
    (cap : SmoothCapRows (fittedRows moving param) rows) (buffer : SectionBuffer (roundSection moving rows))
    {axis : ℝ} (small : axis ^ 2 < 1) {anchor : ℝ × ℝ} (member : anchor ∈ rectangle) :
    let sample := strip (signedAngular moving rows) axis
    ∃ bound : ℝ, 0 ≤ bound ∧ ∀ other ∈ rectangle, ∀ left right : FoldedBindingDisk.Rotation,
      let chord := dist (place left (sample anchor)) (place right (sample other))
      dist (matrixDirection anchor.1 left) (matrixDirection other.1 right) ≤ bound * chord ∧
        dist anchor.2 other.2 ≤ bound * chord := by
  intro sample
  have absSmall : |axis| < 1 := by nlinarith [sq_abs axis, sq_nonneg (|axis| - 1)]
  obtain ⟨localBound,localNonneg,control⟩ := meridian_bound tube cap buffer absSmall member
  obtain ⟨lower,positive,stretch⟩ := buffer.stretches
  have gaps (pair : ℝ × ℝ) (inside : pair ∈ rectangle) (index : Fin 3) :
      lower * sliceGap (sourceSample pair.1) index ≤ sliceGap (sample pair) index := by
    dsimp only [sample,strip]
    rw [parallel_at_square]
    exact (stretch _ ⟨sq_nonneg _,small⟩ _ inside.1 _ (abs_le.mpr inside.2)).2 index
  have ordered (pair : ℝ × ℝ) (inside : pair ∈ rectangle) (index : Fin 3) : 0 ≤ sliceGap (sample pair) index :=
    (mul_nonneg positive.le (FoldedBufferSampleRecovery.source_gap_nonneg inside.1 index)).trans (gaps pair inside index)
  refine ⟨2 * lower⁻¹ + 2 * localBound, by positivity, ?_⟩
  intro other inside left right chord
  have canonical : dist (sample anchor) (sample other) ≤ chord := ordered_distance (ordered _ member) (ordered _ inside) left right
  have localControl : dist anchor other ≤ localBound * dist (sample anchor) (sample other) := by
    rw [dist_comm anchor other, dist_comm (sample anchor) (sample other)]
    exact control other inside
  have pairBound := localControl.trans (mul_le_mul_of_nonneg_left canonical localNonneg)
  have leftBound : dist anchor.1 other.1 ≤ dist anchor other := by rw [Prod.dist_eq]; exact le_max_left ..
  have rightBound : dist anchor.2 other.2 ≤ dist anchor other := by rw [Prod.dist_eq]; exact le_max_right ..
  constructor
  · have fixed := fixed_distance member.1 positive (gaps anchor member) left right
    have triangle := dist_triangle (place left (sample anchor)) (place right (sample other)) (place right (sample anchor))
    rw [same_frame, dist_comm (sample other) (sample anchor)] at triangle
    have doubled : dist (place left (sample anchor)) (place right (sample anchor)) ≤ 2 * chord := by linarith only [triangle,canonical]
    have orbitBound := fixed.trans (mul_le_mul_of_nonneg_left doubled (inv_nonneg.mpr positive.le))
    have sectionBound := direction_distance right anchor.1 other.1
    have paths := dist_triangle (matrixDirection anchor.1 left) (matrixDirection anchor.1 right) (matrixDirection other.1 right)
    linarith only [orbitBound,sectionBound,paths,leftBound,pairBound]
  · exact (rightBound.trans pairBound).trans (mul_le_mul_of_nonneg_right (by linarith [inv_nonneg.mpr positive.le]) dist_nonneg)

end Cartan.FoldedSignedOrbitDistance
