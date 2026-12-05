import Mathlib

noncomputable section

open Set Filter
open scoped Topology BigOperators ContDiff

namespace Cartan.TraceRegularity
namespace Analysis
namespace Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_uniform_iteratedFDerivWithin_bound_of_contDiffOn
    {f : E → ℝ} {s : Set E} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s)
    {K : Set E} (hK : IsCompact K) (hKsub : K ⊆ s) (N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y ∈ K, ∀ m : ℕ, m ≤ N →
      ‖iteratedFDerivWithin ℝ m f s y‖ ≤ B := by
  classical
  have hper : ∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ y ∈ K,
      ‖iteratedFDerivWithin ℝ m f s y‖ ≤ B := by
    intro m
    have hcont : ContinuousOn
        (fun y => iteratedFDerivWithin ℝ m f s y) s :=
      hf.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) hs.uniqueDiffOn
    have hcontK : ContinuousOn (fun y => ‖iteratedFDerivWithin ℝ m f s y‖) K :=
      (hcont.mono hKsub).norm
    by_cases hKe : K = ∅
    · exact ⟨0, le_refl 0, fun y hy => absurd (hKe ▸ hy) (Set.notMem_empty _)⟩
    obtain ⟨C, hC⟩ := hK.bddAbove_image hcontK
    refine ⟨max C 0, le_max_right _ _, fun y hy => ?_⟩
    exact (hC ⟨y, hy, rfl⟩).trans (le_max_left _ _)
  choose Bm hBm_nn hBm using hper
  refine ⟨∑ m ∈ Finset.range (N + 1), Bm m, Finset.sum_nonneg fun m _ => hBm_nn m, ?_⟩
  intro y hy m hmN
  refine (hBm m y hy).trans ?_
  exact Finset.single_le_sum (f := fun m => Bm m) (fun i _ => hBm_nn i)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hmN))

end Calculus
end Analysis
end Cartan.TraceRegularity

end
