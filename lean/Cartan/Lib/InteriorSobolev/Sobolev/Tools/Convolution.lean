import Mathlib

noncomputable section

open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal NNReal Convolution Pointwise

namespace Cartan.TraceRegularity.Analysis.Sobolev

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
lemma lipschitz_of_contDiff_compactSupport
    {η : E → ℝ} (hη_C1 : ContDiff ℝ 1 η) (hη_compact : HasCompactSupport η) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y, ‖η x - η y‖ ≤ L * ‖x - y‖ := by
  have hfderiv_cont : Continuous (fderiv ℝ η) := hη_C1.continuous_fderiv (by simp)
  have hfderiv_compact : HasCompactSupport (fderiv ℝ η) := hη_compact.fderiv ℝ
  rcases hfderiv_cont.bounded_above_of_compact_support hfderiv_compact with ⟨C, hC⟩
  refine ⟨max C 0, le_max_right _ _, fun x y => ?_⟩
  have hbnd : ∀ z, ‖fderiv ℝ η z‖ ≤ max C 0 := fun z =>
    (hC z).trans (le_max_left _ _)
  have hbnd_nn : ∀ z, ‖fderiv ℝ η z‖₊ ≤
      NNReal.mk (max C 0) (le_max_right _ _) := by
    intro z
    change ‖fderiv ℝ η z‖ ≤ max C 0
    exact hbnd z
  have hLip : LipschitzWith (NNReal.mk (max C 0) (le_max_right _ _)) η :=
    lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
      (hη_C1.differentiable (by norm_cast)) hbnd_nn
  have hdist : dist (η x) (η y) ≤ max C 0 * dist x y := by
    have := hLip.dist_le_mul x y
    change dist (η x) (η y) ≤ max C 0 * dist x y at this
    exact this
  rw [show ‖η x - η y‖ = dist (η x) (η y) from (Real.dist_eq _ _).symm,
    show ‖x - y‖ = dist x y from (dist_eq_norm _ _).symm]
  exact hdist

end Cartan.TraceRegularity.Analysis.Sobolev
