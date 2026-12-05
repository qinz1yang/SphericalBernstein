import Cartan.Lib.PhysicalTubeTransfer

open scoped InnerProductSpace

namespace Cartan.Proof.BoundedShapeRay

private theorem angle_gap {angle : ℝ} (strip : |angle| < Real.arctan (1 / 49)) :
    0 < Real.cos angle ∧ 48 * |Real.sin angle| < Real.cos angle := by
  have half := strip.trans (Real.arctan_lt_pi_div_two _)
  have cosPos := Real.cos_pos_of_mem_Ioo (abs_lt.mp half)
  have comparison := Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two (abs_nonneg angle)
    (Real.arctan_lt_pi_div_two _) strip
  rw [Real.tan_arctan, Real.tan_eq_sin_div_cos, Real.cos_abs,
    ← Real.abs_sin_eq_sin_abs_of_abs_le_pi (by linarith [Real.pi_pos] : |angle| ≤ Real.pi)]
    at comparison
  have bound := (div_lt_iff₀ cosPos).mp comparison
  exact ⟨cosPos, by linarith [abs_nonneg (Real.sin angle)]⟩

theorem kernel_components {ambient : ℕ} {position normal baseVelocity normalVelocity : Vec ambient}
    {angle speed : ℝ} (strip : |angle| < Real.arctan (1 / 49))
    (orthogonal : inner ℝ normal position = 0) (unit : ‖normal‖ = 1)
    (perpendicular : inner ℝ normal baseVelocity = 0) (unitDeriv : inner ℝ normal normalVelocity = 0)
    (control : ‖normalVelocity‖ ≤ 48 * ‖baseVelocity‖)
    (vanish : (Real.cos angle • baseVelocity + (speed * -Real.sin angle) • position) +
      (Real.sin angle • normalVelocity + (speed * Real.cos angle) • normal) = 0) :
    speed = 0 ∧ baseVelocity = 0 := by
  obtain ⟨cosPos, gap⟩ := angle_gap strip
  have pairing := congrArg (inner ℝ normal) vanish
  simp only [inner_add_right, real_inner_smul_right, orthogonal, perpendicular, unitDeriv,
    real_inner_self_eq_norm_sq, unit, one_pow, mul_one, mul_zero, add_zero, zero_add,
    inner_zero_right] at pairing
  have speedZero := (mul_eq_zero.mp pairing).resolve_right cosPos.ne'
  subst speed
  simp only [zero_mul, zero_smul, add_zero] at vanish
  have normEq := congrArg norm (eq_neg_of_add_eq_zero_left vanish)
  simp only [norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos cosPos] at normEq
  refine ⟨rfl, of_not_not (fun nonzero => ?_)⟩
  have strict := mul_lt_mul_of_pos_right gap (norm_pos_iff.mpr nonzero)
  have weak := mul_le_mul_of_nonneg_left control (abs_nonneg (Real.sin angle))
  nlinarith

end Cartan.Proof.BoundedShapeRay
