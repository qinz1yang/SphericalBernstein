import Cartan.Lib.NormalTubeCoords

noncomputable section

open Set Filter MeasureTheory Topology
open scoped ContDiff

namespace Cartan.CompactRoundPatchMeasure

open Cartan.Round Cartan.NormalTube

theorem surface_measure_lt_top {dim : ℕ} {surface : Set (Cartan.Sphere (dim + 1))}
    {normal : Space (dim + 2) → Space (dim + 2)} (compact : IsCompact surface)
    (regular : Regular dim (inSpace surface)) (unit : UnitNormal dim (inSpace surface) normal) :
    μH[(dim : ℝ)] surface < ⊤ := by
  rw [← isometry_subtype_coe.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg dim)) surface]
  apply (compact.image continuous_subtype_val).measure_lt_top_of_nhdsWithin
  intro point member
  obtain ⟨⟨chart, base⟩, rfl, domain, inside, param⟩ := regular point member
  have model : IsNormalChart (inSpace surface) normal chart domain :=
    ⟨param, fun _ hp => sphere_of_mem hp, unit⟩
  obtain ⟨bound, region, near, lip⟩ := ((model.contDiffAt_X inside).of_le
    (show 1 ≤ (∞ : ℕ∞ω) by decide)).exists_lipschitzOnWith
  obtain ⟨radius, positive, small⟩ := Metric.mem_nhds_iff.mp near
  obtain ⟨delta, delta_pos, cover⟩ := model.exists_eta inside positive
  refine ⟨Metric.ball (chart base) delta ∩ inSpace surface,
    inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds _ delta_pos)) self_mem_nhdsWithin, ?_⟩
  apply (measure_mono (t := chart '' Metric.ball base radius) (fun pos hp => cover pos hp.2 hp.1)).trans_lt
  apply ((lip.mono small).hausdorffMeasure_image_le (Nat.cast_nonneg dim)).trans_lt
  apply ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (Nat.cast_nonneg dim) ENNReal.coe_ne_top)
  apply (measure_mono Metric.ball_subset_closedBall).trans_lt
  simpa using (isCompact_closedBall base radius).measure_lt_top
    (μ := (μH[(Module.finrank ℝ (Space dim) : ℝ)] : Measure (Space dim)))

end Cartan.CompactRoundPatchMeasure
