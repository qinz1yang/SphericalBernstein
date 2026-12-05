import Mathlib

noncomputable section

open MeasureTheory Set Filter Topology Metric Function
open scoped ENNReal NNReal

namespace Cartan.TraceRegularity
namespace Analysis
namespace Sobolev
namespace EuclideanMorrey
variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
theorem exists_smooth_cutoff_ball
    {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR : 0 < R) :
    ∃ η : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) η ∧
      HasCompactSupport η ∧
      Set.range η ⊆ Set.Icc (0 : ℝ) 1 ∧
      (∀ x ∈ Metric.closedBall x₀ (3 * R / 4), η x = 1) ∧
      tsupport η ⊆ Metric.closedBall x₀ (7 * R / 8) := by
  classical
  have hR34_pos : 0 < 3 * R / 4 := by linarith
  have hR78_pos : 0 < 7 * R / 8 := by linarith
  have hR_pos : 0 < R := hR
  have hδ_pos : (0 : ℝ) < R / 16 := by linarith
  have hclosed_R34 : IsClosed (Metric.closedBall x₀ (3 * R / 4)) :=
    Metric.isClosed_closedBall
  have hopen_R78 : IsOpen (Metric.thickening (R / 16) (Metric.closedBall x₀ (3 * R / 4))) :=
    isOpen_thickening
  have hRsub : Metric.closedBall x₀ (3 * R / 4) ⊆
      Metric.thickening (R / 16) (Metric.closedBall x₀ (3 * R / 4)) :=
    Metric.self_subset_thickening hδ_pos _
  rcases exists_contMDiff_support_eq_eq_one_iff
      (I := modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin d)))
      (s := Metric.thickening (R / 16) (Metric.closedBall x₀ (3 * R / 4)))
      (t := Metric.closedBall x₀ (3 * R / 4))
      hopen_R78 hclosed_R34 hRsub with
    ⟨η, hη_smooth, hη_range, hη_support, hη_one_iff⟩
  have h_support_in_closedBall :
      tsupport η ⊆ Metric.closedBall x₀ (7 * R / 8) := by
    have hRR_le : 3 * R / 4 + R / 16 ≤ 7 * R / 8 := by linarith
    have h_closed : IsClosed (Metric.closedBall x₀ (7 * R / 8)) :=
      Metric.isClosed_closedBall
    rw [tsupport, hη_support]
    refine closure_minimal ?_ h_closed
    intro y hy
    rw [Metric.mem_thickening_iff] at hy
    rcases hy with ⟨z, hz_mem, hyz⟩
    rw [Metric.mem_closedBall] at hz_mem ⊢
    calc dist y x₀ ≤ dist y z + dist z x₀ := dist_triangle _ _ _
      _ ≤ R / 16 + 3 * R / 4 := by
          have hyz_le : dist y z ≤ R / 16 := le_of_lt hyz
          linarith
      _ ≤ 7 * R / 8 := by linarith
  refine ⟨η, contMDiff_iff_contDiff.mp hη_smooth, ?_, hη_range, ?_, h_support_in_closedBall⟩
  · refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (x := x₀) (7 * R / 8)) ?_
    exact (subset_tsupport _).trans h_support_in_closedBall
  · intro x hx
    exact (hη_one_iff x).1 hx

omit [NeZero d] in
theorem exists_smooth_cutoff_inner
    {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR : 0 < R) :
    ∃ χ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) χ ∧
      HasCompactSupport χ ∧
      Set.range χ ⊆ Set.Icc (0 : ℝ) 1 ∧
      (∀ x ∈ Metric.closedBall x₀ (R / 4), χ x = 1) ∧
      tsupport χ ⊆ Metric.closedBall x₀ (R / 3) := by
  classical
  have hδ_pos : (0 : ℝ) < R / 24 := by linarith
  have hclosed : IsClosed (Metric.closedBall x₀ (R / 4)) := Metric.isClosed_closedBall
  have hopen_thick : IsOpen (Metric.thickening (R / 24) (Metric.closedBall x₀ (R / 4))) :=
    isOpen_thickening
  have hsub : Metric.closedBall x₀ (R / 4) ⊆
      Metric.thickening (R / 24) (Metric.closedBall x₀ (R / 4)) :=
    Metric.self_subset_thickening hδ_pos _
  rcases exists_contMDiff_support_eq_eq_one_iff
      (I := modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin d)))
      (s := Metric.thickening (R / 24) (Metric.closedBall x₀ (R / 4)))
      (t := Metric.closedBall x₀ (R / 4))
      hopen_thick hclosed hsub with
    ⟨χ, hχ_smooth, hχ_range, hχ_support, hχ_one_iff⟩
  have h_support_in_closedBall :
      tsupport χ ⊆ Metric.closedBall x₀ (R / 3) := by
    have h_closed_R3 : IsClosed (Metric.closedBall x₀ (R / 3)) := Metric.isClosed_closedBall
    rw [tsupport, hχ_support]
    refine closure_minimal ?_ h_closed_R3
    intro y hy
    rw [Metric.mem_thickening_iff] at hy
    rcases hy with ⟨z, hz_mem, hyz⟩
    rw [Metric.mem_closedBall] at hz_mem ⊢
    calc dist y x₀ ≤ dist y z + dist z x₀ := dist_triangle _ _ _
      _ ≤ R / 24 + R / 4 := by
          have hyz_le : dist y z ≤ R / 24 := le_of_lt hyz
          linarith
      _ ≤ R / 3 := by linarith
  refine ⟨χ, contMDiff_iff_contDiff.mp hχ_smooth, ?_, hχ_range, ?_, h_support_in_closedBall⟩
  · refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (x := x₀) (R / 3)) ?_
    exact (subset_tsupport _).trans h_support_in_closedBall
  · intro x hx
    exact (hχ_one_iff x).1 hx

end EuclideanMorrey
end Sobolev
end Analysis
end Cartan.TraceRegularity
