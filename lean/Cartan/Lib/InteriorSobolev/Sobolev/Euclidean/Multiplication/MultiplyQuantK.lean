import Mathlib

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace Cartan.TraceRegularity
namespace Analysis
namespace Sobolev
namespace Euclidean

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section LeibnizQuant

variable [NeZero d]

end LeibnizQuant

theorem exists_uniform_iteratedFDeriv_bound_of_smooth_compactSupport
    {η : E → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη_compact : HasCompactSupport η)
    (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ∀ j ≤ m, ‖iteratedFDeriv ℝ j η x‖ ≤ C := by
  classical
  have h_per_j : ∀ j, ∃ Cj : ℝ, 0 ≤ Cj ∧
      ∀ x : E, ‖iteratedFDeriv ℝ j η x‖ ≤ Cj := by
    intro j
    have h_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun x => iteratedFDeriv ℝ j η x) := by
      have h := hη.iteratedFDeriv_right' (m := (⊤ : ℕ∞)) (i := j)
      simpa using h
    have h_support : HasCompactSupport (fun x => iteratedFDeriv ℝ j η x) :=
      hη_compact.iteratedFDeriv (𝕜 := ℝ) j
    obtain ⟨M, hM⟩ := h_support.exists_bound_of_continuous h_smooth.continuous
    refine ⟨max 0 M, le_max_left _ _, ?_⟩
    intro x
    exact (hM x).trans (le_max_right _ _)
  let Cj : ℕ → ℝ := fun j => Classical.choose (h_per_j j)
  have hCj_nn : ∀ j, 0 ≤ Cj j := fun j => (Classical.choose_spec (h_per_j j)).1
  have hCj_bound : ∀ j, ∀ x : E, ‖iteratedFDeriv ℝ j η x‖ ≤ Cj j := fun j =>
    (Classical.choose_spec (h_per_j j)).2
  have h_nonempty : (Finset.range (m + 1)).Nonempty :=
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
  let C : ℝ := (Finset.range (m + 1)).sup' h_nonempty Cj
  have hC_ge : ∀ j ∈ Finset.range (m + 1), Cj j ≤ C := fun j hj =>
    Finset.le_sup' Cj hj
  have hC_nn : 0 ≤ C :=
    le_trans (hCj_nn 0) (hC_ge 0 (Finset.mem_range.mpr (Nat.zero_lt_succ _)))
  refine ⟨C, hC_nn, ?_⟩
  intro x j hj
  have hj_mem : j ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  exact le_trans (hCj_bound j x) (hC_ge j hj_mem)

end Euclidean
end Sobolev
end Analysis
end Cartan.TraceRegularity
