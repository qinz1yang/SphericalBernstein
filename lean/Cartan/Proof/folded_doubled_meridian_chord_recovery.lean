import Cartan.Spec.folded_doubled_meridian_chord_recovery
import Cartan.Lib.FoldedCompactChartRecovery

open Set Filter Metric Topology
open scoped ContDiff

namespace Cartan.Proof

open Folded FoldedCenterPreparation FoldedSquareTube FoldedSignedAxialSlice
  FoldedSignedParallelCoordinates FoldedCompactChartRecovery

theorem folded_doubled_meridian_chord_recovery :
    Cartan.Spec.folded_doubled_meridian_chord_recovery := by
  intro moving param tube rows cap sectionMap buffer square squareMem anchor anchorMem sample
  let axis := Real.sqrt square
  let mapping := chart (signedAngular moving rows)
  have axisNonneg : 0 ≤ axis := Real.sqrt_nonneg _
  have axisSquare : axis ^ 2 = square := Real.sq_sqrt squareMem.1
  have axisSmall : axis < 1 := by nlinarith only [axisSquare, squareMem.2, sq_nonneg (axis - 1)]
  have valid (pair : ℝ × ℝ) (inside : pair ∈ rectangle) : (axis, pair) ∈ compactDomain axis :=
    ⟨⟨by linarith, le_rfl⟩, inside⟩
  have identify (pair : ℝ × ℝ) : mapping (axis, pair) = (axis, sample pair) := by
    change (axis, parallelSlice (signedAngular moving rows) axis pair.1 pair.2) =
      (axis, parallelSlice (sliceAtSquare (roundSection moving rows)) square pair.1 pair.2)
    rw [parallel_at_square, axisSquare]
  obtain ⟨recover, region, near, regionOpen, regular, reads⟩ :=
    recover_signed_chamber tube rows cap buffer axisSmall (valid anchor anchorMem)
  have atAnchor := regular.contDiffAt (regionOpen.mem_nhds (mem_of_mem_nhds near))
  obtain ⟨lip, window, neighborhood, estimate⟩ :=
    (atAnchor.hasStrictFDerivAt (by simp)).exists_lipschitzOnWith
  obtain ⟨radius, positive, ballSub⟩ := Metric.mem_nhds_iff.mp (inter_mem near neighborhood)
  have anchorIn := ballSub (Metric.mem_ball_self positive)
  obtain ⟨diameter, diameterBound⟩ := Metric.isBounded_iff.mp
    (show IsCompact rectangle from isCompact_Icc.prod isCompact_Icc).isBounded
  have diameterNonneg := dist_nonneg.trans (diameterBound anchorMem anchorMem)
  refine ⟨max (lip : ℝ) (diameter / radius), lip.coe_nonneg.trans (le_max_left ..), ?_⟩
  intro other inside
  rw [dist_comm anchor other, dist_comm (sample anchor) (sample other)]
  have sameDist : dist (mapping (axis, other)) (mapping (axis, anchor)) =
      dist (sample other) (sample anchor) := by rw [identify, identify, dist_prod_same_left]
  by_cases close : dist (sample other) (sample anchor) < radius
  · have otherIn := ballSub (show mapping (axis, other) ∈ Metric.ball (mapping (axis, anchor)) radius
        from sameDist.trans_lt close)
    have control := estimate.dist_le_mul _ otherIn.2 _ anchorIn.2
    rw [reads _ (valid other inside) otherIn.1, reads _ (valid anchor anchorMem) anchorIn.1,
      dist_prod_same_left, sameDist] at control
    exact control.trans (mul_le_mul_of_nonneg_right (le_max_left ..) dist_nonneg)
  · have large := mul_le_mul_of_nonneg_left (le_of_not_gt close) (div_nonneg diameterNonneg positive.le)
    rw [div_mul_cancel₀ _ positive.ne'] at large
    exact (diameterBound inside anchorMem).trans
      (large.trans (mul_le_mul_of_nonneg_right (le_max_right ..) dist_nonneg))

end Cartan.Proof
