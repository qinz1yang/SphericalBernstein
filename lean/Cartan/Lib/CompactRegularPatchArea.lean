import Cartan.Lib.RoundPatchFieldExtension
import Cartan.Lib.RoundPatchLocalRetraction

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff ENNReal

namespace Cartan.CompactRegularPatchArea

open Round

theorem chosen_at {dim ambient : ℕ} {surface : Set (Space ambient)} (regular : Regular dim surface)
    {point : Space ambient} (mem : point ∈ surface) : (patchAt dim surface point).At surface point := by
  classical
  simpa only [patchAt, dite_eq_left (regular point mem)] using (regular point mem).choose_spec

theorem finite_area {dim : ℕ} {surface : Set (Sphere (dim + 1))} (compact : IsCompact surface)
    (regular : Regular dim (inSpace surface)) :
    (μH[(dim : ℝ)] : Measure (Sphere (dim + 1))) surface < ⊤ := by
  rw [← isometry_subtype_coe.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg dim)) surface]
  change (μH[(dim : ℝ)] : Measure (Space (dim + 2))) (inSpace surface) < ⊤
  apply (compact.image continuous_subtype_val).measure_lt_top_of_nhdsWithin
  intro point mem
  obtain ⟨patch, atPatch⟩ := regular point mem
  have smooth : ContDiffAt ℝ 1 patch.chart patch.base := atPatch.smoothAt.of_le (by simp)
  obtain ⟨bound, test, near, lip⟩ := smooth.exists_lipschitzOnWith
  obtain ⟨radius, positive, sub⟩ := Metric.mem_nhds_iff.mp near
  refine ⟨patch.chart '' Metric.ball patch.base radius, ?_, ?_⟩
  · change patch.chart '' Metric.ball patch.base radius ∈ 𝓝[inSpace surface] point
    rw [← PatchFieldExtension.map_chart_nhds atPatch]
    exact Filter.image_mem_map (Metric.ball_mem_nhds _ positive)
  · apply ((lip.mono sub).hausdorffMeasure_image_le (Nat.cast_nonneg dim)).trans_lt
    rw [ENNReal.rpow_natCast]
    apply ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top)
    apply (measure_mono Metric.ball_subset_closedBall).trans_lt
    simpa using (isCompact_closedBall patch.base radius).measure_lt_top
      (μ := (μH[(Module.finrank ℝ (Space dim) : ℝ)] : Measure (Space dim)))

end Cartan.CompactRegularPatchArea
