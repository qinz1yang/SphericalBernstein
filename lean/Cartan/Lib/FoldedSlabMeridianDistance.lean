import Cartan.Lib.FoldedPhysicalParallelCoordinates
import Cartan.Lib.FoldedInteriorAngularChart

noncomputable section

open Set Filter Metric Topology
open scoped ContDiff

namespace Cartan.FoldedSlabMeridianDistance

open Folded FoldedCenterPreparation FoldedSquareTube FoldedSignedParallelCoordinates
  FoldedPhysicalParallelCoordinates FoldedCompactChartRecovery FoldedSignedAxialSlice

theorem centered {moving : MovingData} {param : ℝ} (tube : BufferedTube moving param)
    {rows : BandRows} (cap : SmoothCapRows (fittedRows moving param) rows)
    (buffer : SectionBuffer (roundSection moving rows)) (time : ℝ) {base : ℝ × ℝ}
    (member : base ∈ rectangle) :
    let sample := strip (sectionSlice (roundSection moving rows)) time
    ∃ bound : ℝ, 0 ≤ bound ∧ ∀ other ∈ rectangle,
      dist other base ≤ bound * dist (sample other) (sample base) := by
  intro sample
  let axis := timeAxis time
  let mapping := chart (signedAngular moving rows)
  have axisPos : 0 ≤ axis := Real.sqrt_nonneg _
  have axisSmall : axis < 1 := by
    have sqSmall := (timeAxis_sq time).trans_lt (FoldedSquareInverse.logSquare_mem time).2
    nlinarith only [sqSmall, sq_nonneg (axis - 1)]
  have valid (pair : ℝ × ℝ) (hp : pair ∈ rectangle) : (axis,pair) ∈ compactDomain axis :=
    ⟨⟨by linarith, le_rfl⟩,hp⟩
  have identify (pair : ℝ × ℝ) : mapping (axis,pair) = (axis,sample pair) := by
    change (_,parallelSlice (signedAngular moving rows) axis _ _) =
      (_,parallelSlice (sectionSlice (roundSection moving rows)) time _ _)
    rw [parallel_at_square, FoldedInteriorAngularChart.parallel_at_logSquare, timeAxis_sq]
  obtain ⟨recover, region, near, regionOpen, regular, reads⟩ :=
    recover_signed_chamber tube rows cap buffer axisSmall (valid base member)
  have atBase := regular.contDiffAt (regionOpen.mem_nhds (mem_of_mem_nhds near))
  obtain ⟨lip, window, neighborhood, estimate⟩ := (atBase.hasStrictFDerivAt (by simp)).exists_lipschitzOnWith
  obtain ⟨radius, positive, ballSub⟩ := Metric.mem_nhds_iff.mp (inter_mem near neighborhood)
  have baseIn := ballSub (Metric.mem_ball_self positive)
  obtain ⟨diameter, diameterBound⟩ := Metric.isBounded_iff.mp
    (show IsCompact rectangle from isCompact_Icc.prod isCompact_Icc).isBounded
  have diameterNonneg := dist_nonneg.trans (diameterBound member member)
  refine ⟨max (lip : ℝ) (diameter / radius), lip.coe_nonneg.trans (le_max_left ..), ?_⟩
  intro other inside
  have sameDist : dist (mapping (axis,other)) (mapping (axis,base)) = dist (sample other) (sample base) := by
    rw [identify,identify,dist_prod_same_left]
  by_cases close : dist (sample other) (sample base) < radius
  · have otherIn := ballSub (show mapping (axis,other) ∈ Metric.ball (mapping (axis,base)) radius from sameDist.trans_lt close)
    have control := estimate.dist_le_mul _ otherIn.2 _ baseIn.2
    rw [reads _ (valid other inside) otherIn.1, reads _ (valid base member) baseIn.1,
      dist_prod_same_left, sameDist] at control
    exact control.trans (mul_le_mul_of_nonneg_right (le_max_left ..) dist_nonneg)
  · have large := mul_le_mul_of_nonneg_left (le_of_not_gt close) (div_nonneg diameterNonneg positive.le)
    rw [div_mul_cancel₀ _ positive.ne'] at large
    exact (diameterBound inside member).trans (large.trans (mul_le_mul_of_nonneg_right (le_max_right ..) dist_nonneg))

end Cartan.FoldedSlabMeridianDistance
