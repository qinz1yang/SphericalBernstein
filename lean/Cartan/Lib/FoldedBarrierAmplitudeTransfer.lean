import Cartan.Lib.FoldedBindingBarrierComparison

noncomputable section

namespace Cartan.FoldedBarrierAmplitudeTransfer

open Set

theorem signed_drop {amp original prepared loss : ℝ}
    (drop : amp * original ≤ -(amp ^ 2)) (close : |prepared - original| ≤ loss * |amp|) :
    amp * prepared ≤ -(1 - loss) * amp ^ 2 := by
  have bound := (le_abs_self (amp * (prepared - original))).trans <|
    (abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left close (abs_nonneg amp))
  rw [← mul_left_comm, ← sq, sq_abs] at bound
  linarith only [drop, bound]

theorem increment_error {before after : ℝ → ℝ} {limit loss amp : ℝ} (inside : |amp| ≤ limit)
    (diff : ∀ scale, |scale| ≤ limit → DifferentiableAt ℝ (after - before) scale)
    (small : ∀ scale, |scale| ≤ limit → |deriv (after - before) scale| ≤ loss) :
    |(after amp - after 0) - (before amp - before 0)| ≤ loss * |amp| := by
  have pos := (abs_nonneg amp).trans inside
  have bound := (convex_Icc (-limit) limit).norm_image_sub_le_of_norm_deriv_le
    (fun scale h => diff scale (abs_le.mpr h))
    (fun scale h => small scale (abs_le.mpr h)) (show (0 : ℝ) ∈ Icc (-limit) limit from ⟨by linarith, pos⟩)
    (abs_le.mp inside)
  simpa only [Pi.sub_apply, Real.norm_eq_abs, sub_zero, show (after amp - before amp) -
    (after 0 - before 0) = (after amp - after 0) - (before amp - before 0) by ring] using bound

end Cartan.FoldedBarrierAmplitudeTransfer
