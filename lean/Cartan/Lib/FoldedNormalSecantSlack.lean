import Cartan.Defs

noncomputable section

open Filter Topology

namespace Cartan.FoldedNormalSecantSlack

theorem local_comparison {domain target : Type*} [NormedAddCommGroup domain] [NormedSpace ℝ domain]
    [FiniteDimensional ℝ domain] [NormedAddCommGroup target] [NormedSpace ℝ target]
    {position normal : domain → target} {point : domain} {small large : ℝ}
    (positionDiff : DifferentiableAt ℝ position point) (normalDiff : DifferentiableAt ℝ normal point)
    (rank : Function.Injective (fderiv ℝ position point)) (nonnegative : 0 ≤ small) (slack : small < large)
    (bound : ∀ vec, ‖fderiv ℝ normal point vec‖ ≤ small * ‖fderiv ℝ position point vec‖) :
    ∀ᶠ other in 𝓝 point, dist (normal other) (normal point) ≤ large * dist (position other) (position point) := by
  obtain ⟨inverse, positive, anti⟩ := (fderiv ℝ position point).toLinearMap.injective_iff_antilipschitz.mp rank
  have invPos : 0 < (inverse : ℝ) := positive
  have largePos : 0 < large := nonnegative.trans_lt slack
  let err : ℝ := (large - small) / ((1 + large) * inverse)
  have errPos : 0 < err := div_pos (sub_pos.mpr slack) (mul_pos (by linarith) invPos)
  have coeff : (1 + large) * err * inverse = large - small := by dsimp [err]; field_simp
  filter_upwards [positionDiff.hasFDerivAt.isLittleO.bound errPos, normalDiff.hasFDerivAt.isLittleO.bound errPos] with other posNor normalNor
  let displacement := other - point
  let pos := fderiv ℝ position point displacement
  let nor := fderiv ℝ normal point displacement
  have invBound : ‖displacement‖ ≤ (inverse : ℝ) * ‖pos‖ := by
    simpa [dist_zero_right, pos] using anti.le_mul_dist displacement 0
  have num : ‖normal other - normal point‖ ≤ err * ‖displacement‖ + ‖nor‖ := by
    have h := norm_add_le (normal other - normal point - nor) nor
    rw [sub_add_cancel] at h
    exact h.trans (add_le_add normalNor le_rfl)
  have den : ‖pos‖ ≤ err * ‖displacement‖ + ‖position other - position point‖ := by
    have h := norm_add_le (pos - (position other - position point)) (position other - position point)
    rw [sub_add_cancel, norm_sub_rev pos] at h
    exact h.trans (add_le_add posNor le_rfl)
  have bothErr : (1 + large) * err * ‖displacement‖ ≤ (large - small) * ‖pos‖ := by
    simpa only [← mul_assoc, coeff] using mul_le_mul_of_nonneg_left invBound (mul_nonneg (by linarith : 0 ≤ 1 + large) errPos.le)
  rw [dist_eq_norm, dist_eq_norm]
  linarith only [num, mul_le_mul_of_nonneg_left den largePos.le, bothErr, show ‖nor‖ ≤ small * ‖pos‖ from bound displacement]

end Cartan.FoldedNormalSecantSlack
