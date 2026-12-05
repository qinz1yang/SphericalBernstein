import Cartan.Lib.FoldedGateJacobiDenseIndex
import Cartan.Lib.RealGapInverseBound
import Cartan.Proof.spectral_common_projection_of_shifted_counts

noncomputable section

open Set Filter Topology
open scoped InnerProductSpace

namespace Cartan.FoldedGateJacobiCenterGap

open Spectral FoldedGateJacobiDenseIndex

theorem dense_test_gap {Energy Test : Type} [NormedAddCommGroup Energy] [InnerProductSpace ℝ Energy] [CompleteSpace Energy]
    [AddCommGroup Test] [Module ℝ Test] (embed : Test →ₗ[ℝ] Energy) (dense : DenseRange embed)
    (operator : Energy →L[ℝ] Energy) (adjoint : IsSelfAdjoint operator) {gap : ℝ} (positive : 0 < gap) {count : ℕ}
    (brackets : BracketsIndex count (shiftedValue operator gap ∘ embed) (shiftedValue operator (-gap) ∘ embed))
    (vector : Energy) (bound : ℝ) (nonnegative : 0 ≤ bound)
    (tests : ∀ test, ‖embed test‖ ≤ 1 → |inner ℝ (operator vector) (embed test)| ≤ bound) : gap * ‖vector‖ ≤ bound := by
  have transfer (cut : ℝ) (size : ℕ) := negative_plane_dense_iff embed dense (shiftedValue operator cut)
    (Proof.DenseFaceTrial.continuous_shiftedValue operator cut) (Proof.DenseFaceTrial.shiftedValue_smul operator cut) size
  have extended : BracketsIndex count (shiftedValue operator gap) (shiftedValue operator (-gap)) :=
    ⟨fun bad => brackets.1 ((transfer gap _).2 bad), (transfer (-gap) _).1 brackets.2⟩
  have excluded := (Proof.spectral_common_projection_of_shifted_counts Energy operator (-gap) gap count adjoint (by linarith) extended).1
  obtain ⟨unit, represents, inverse⟩ := unit_with_inverse_bound_of_gap operator adjoint positive (excluded.mono_right Ioo_subset_Ico_self)
  have lower := lower_norm_of_inverse_bound positive inverse vector
  rw [represents] at lower
  apply lower.trans
  have onTest (test : Test) : |inner ℝ (operator vector) (embed test)| ≤ bound * ‖embed test‖ := by
    by_cases zero : embed test = 0
    · simp [zero]
    have pos := norm_pos_iff.mpr zero
    let scale := ‖embed test‖⁻¹
    have hs : 0 < scale := inv_pos.mpr pos
    have normed : ‖embed (scale • test)‖ ≤ 1 := by simp [scale, norm_smul, pos.ne']
    have estimate := tests (scale • test) normed
    rw [map_smul, real_inner_smul_right, abs_mul, abs_of_pos hs] at estimate
    have clear := mul_le_mul_of_nonneg_left estimate pos.le
    simpa only [scale, ← mul_assoc, mul_inv_cancel₀ pos.ne', one_mul, mul_comm bound] using clear
  have closed : IsClosed {other : Energy | |inner ℝ (operator vector) other| ≤ bound * ‖other‖} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have eqn : |inner ℝ (operator vector) (operator vector)| ≤ bound * ‖operator vector‖ :=
    (closure_minimal (s := range embed) (by rintro _ ⟨test, rfl⟩; exact onTest test) closed) (dense (operator vector))
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at eqn
  by_cases zero : operator vector = 0
  · simpa only [zero, norm_zero] using nonnegative
  · rw [sq] at eqn
    exact le_of_mul_le_mul_right eqn (norm_pos_iff.mpr zero)

end Cartan.FoldedGateJacobiCenterGap
