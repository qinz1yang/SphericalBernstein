import Mathlib

noncomputable section

open Set Filter Topology

namespace Cartan.TransverseRayBarrier

theorem endpoint_of_buffer {safe buffer : Set ℝ} (openSafe : IsOpen safe) (closedBuffer : IsClosed buffer)
    (contained : safe ⊆ buffer) (initial : 0 ∈ safe)
    (improve : ∀ stop ∈ Icc (0 : ℝ) 1, Icc 0 stop ⊆ buffer → stop ∈ safe) : 1 ∈ safe := by
  by_contra escaped
  obtain ⟨stop,first⟩ := (isCompact_Icc.inter_right openSafe.isClosed_compl).exists_isLeast
    (show (Icc (0:ℝ) 1 ∩ safeᶜ).Nonempty from ⟨1,⟨by norm_num,le_rfl⟩,escaped⟩)
  have pos : 0 < stop := lt_of_le_of_ne first.1.1.1 (fun he => first.1.2 (he ▸ initial))
  have before : Ico 0 stop ⊆ buffer := by
    intro time ht
    apply contained
    by_contra left
    exact ht.2.not_ge (first.2 ⟨⟨ht.1, ht.2.le.trans first.1.1.2⟩,left⟩)
  have upto := closure_minimal before closedBuffer
  rw [closure_Ico pos.ne] at upto
  exact first.1.2 (improve stop first.1.1 upto)

theorem change_bound {value : ℝ → ℝ} {time stop bound : ℝ} (pos : 0 ≤ stop)
    (regular : ∀ u ∈ Icc 0 stop, HasDerivAt value (deriv value (u*time)) (u*time) ∧ |deriv value (u*time)| ≤ bound) :
    |value (stop*time) - value 0| ≤ (bound * |time|) * stop := by
  let line := fun u : ℝ => u*time
  have diff (u : ℝ) : HasDerivAt line time u := by simpa [line] using (hasDerivAt_id u).mul_const time
  have estimate := norm_image_sub_le_of_norm_deriv_le_segment' (f := value ∘ line)
    (fun u hu => (((regular u hu).1.comp u (diff u))).hasDerivWithinAt)
    (fun u hu => (show ‖deriv value (u*time) * time‖ ≤ bound * |time| by
      rw [Real.norm_eq_abs,abs_mul]; exact mul_le_mul_of_nonneg_right (regular u ⟨hu.1,hu.2.le⟩).2 (abs_nonneg time)))
    stop ⟨pos,le_rfl⟩
  simpa [line,Real.norm_eq_abs] using estimate

end Cartan.TransverseRayBarrier
