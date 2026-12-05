import Cartan.Lib.FoldedSharpContinuation

namespace Cartan.FoldedHessianIndexComparison

open Spectral

variable {Space : Type*} [AddCommGroup Space] [Module ℝ Space]

theorem brackets_of_comparison {count : ℕ} {lower upper lower' upper' : Space → ℝ}
    (brackets : BracketsIndex count lower upper)
    (below : ∀ vec, lower vec ≤ lower' vec) (above : ∀ vec, upper' vec ≤ upper vec) :
    BracketsIndex count lower' upper' := by
  constructor
  · rintro ⟨plane, finite, rank, negative⟩
    exact brackets.1 ⟨plane, finite, rank, fun vec mem nz => (below vec).trans_lt (negative vec mem nz)⟩
  · obtain ⟨plane, finite, rank, negative⟩ := brackets.2
    exact ⟨plane, finite, rank, fun vec mem nz => (above vec).trans_lt (negative vec mem nz)⟩

theorem center_of_relative_errors {count : ℕ} {center energy smoothed smoothedEnergy : Space → ℝ}
    (brackets : BracketsIndex count (fun vec => center vec - energy vec / 256)
      (fun vec => center vec + energy vec / 256))
    (nonnegative : ∀ vec, 0 ≤ energy vec)
    (formError : ∀ vec, |smoothed vec - center vec| ≤ energy vec / 131072)
    (energyUpper : ∀ vec, smoothedEnergy vec ≤ (1 + 1 / 131072) * energy vec) :
    BracketsIndex count (fun vec => smoothed vec - (255 / 65536) * smoothedEnergy vec)
      (fun vec => smoothed vec + (255 / 65536) * smoothedEnergy vec) := by
  apply brackets_of_comparison brackets
  · intro vec
    have error := (abs_le.mp (formError vec)).1
    linarith only [error, energyUpper vec, nonnegative vec]
  · intro vec
    have error := (abs_le.mp (formError vec)).2
    linarith only [error, energyUpper vec, nonnegative vec]

end Cartan.FoldedHessianIndexComparison
