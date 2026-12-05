import Cartan.Spec.spectral_riesz_on_energy_completion
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Topology.Algebra.LinearMapCompletion

namespace Cartan.Proof

open UniformSpace

theorem spectral_riesz_on_energy_completion : Cartan.Spec.spectral_riesz_on_energy_completion := by
  intro Test _ _ form bound hbound hsymm hform
  -- the continuous bilinear form on the tests
  let Bt : Test →L[ℝ] Test →L[ℝ] ℝ :=
    form.mkContinuous₂ bound (fun x y => by
      rw [Real.norm_eq_abs]; exact hform x y)
  have hBt : ∀ x y, Bt x y = form x y := fun x y => rfl
  -- extend in the first variable, then in the second
  let B1 : Completion Test →L[ℝ] Test →L[ℝ] ℝ := Bt.fromCompletion
  let B2 : Completion Test →L[ℝ] Completion Test →L[ℝ] ℝ := B1.flip.fromCompletion
  have hB2 : ∀ a b : Test, B2 (a : Completion Test) (b : Completion Test) = form b a := by
    intro a b
    simp only [B2, B1, ContinuousLinearMap.fromCompletion_apply_coe, ContinuousLinearMap.flip_apply]
    rfl
  have hcont : Continuous fun p : Completion Test × Completion Test => B2 p.1 p.2 :=
    B2.continuous₂
  have hB2symm : ∀ x y : Completion Test, B2 x y = B2 y x := by
    intro x y
    refine Completion.induction_on₂ x y ?_ ?_
    · exact isClosed_eq hcont (B2.continuous₂.comp continuous_swap)
    · intro a b
      rw [hB2, hB2, hsymm]
  have hB2bound : ∀ x y : Completion Test, |B2 x y| ≤ bound * ‖x‖ * ‖y‖ := by
    intro x y
    refine Completion.induction_on₂ x y ?_ ?_
    · exact isClosed_le (continuous_abs.comp hcont)
        ((continuous_const.mul (continuous_norm.comp continuous_fst)).mul
          (continuous_norm.comp continuous_snd))
    · intro a b
      rw [hB2, Completion.norm_coe, Completion.norm_coe, hsymm]
      exact hform a b
  let op : Completion Test →L[ℝ] Completion Test := InnerProductSpace.continuousLinearMapOfBilin B2
  have hop : ∀ x y : Completion Test, inner ℝ (op x) y = B2 x y := fun x y =>
    InnerProductSpace.continuousLinearMapOfBilin_apply B2 x y
  refine ⟨op, ⟨?_, ?_, ?_⟩, ?_⟩
  · -- self-adjointness
    apply LinearMap.IsSymmetric.isSelfAdjoint
    intro x y
    change inner ℝ (op x) y = inner ℝ x (op y)
    rw [hop, real_inner_comm, hop, hB2symm]
  · -- the norm bound
    refine ContinuousLinearMap.opNorm_le_bound _ hbound (fun x => ?_)
    have h1 : ‖op x‖ ^ 2 ≤ bound * ‖x‖ * ‖op x‖ := by
      rw [← real_inner_self_eq_norm_sq, hop]
      exact le_trans (le_abs_self _) (hB2bound x (op x))
    rcases eq_or_lt_of_le (norm_nonneg (op x)) with h0 | hpos
    · rw [← h0]; exact mul_nonneg hbound (norm_nonneg x)
    · nlinarith
  · intro a b
    rw [hop, hB2, hsymm]
  · -- uniqueness
    rintro op' ⟨_, _, hop'⟩
    ext x
    refine ext_inner_right ℝ (fun y => ?_)
    refine Completion.induction_on₂ x y ?_ ?_
    · exact isClosed_eq ((continuous_inner).comp
          ((op'.continuous.comp continuous_fst).prodMk continuous_snd))
        ((continuous_inner).comp ((op.continuous.comp continuous_fst).prodMk continuous_snd))
    · intro a b
      rw [hop', hop, hB2, hsymm]

end Cartan.Proof
