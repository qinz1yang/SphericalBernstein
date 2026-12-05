import Mathlib

noncomputable section

open Set MeasureTheory Real

namespace Cartan.Round

private theorem quotient_boundary_cont {value mode : ℝ → ℝ} {base : ℝ}
    (hv : DifferentiableAt ℝ value base) (hm : DifferentiableAt ℝ mode base)
    (vzero : value base = 0) (mzero : mode base = 0) (simple : deriv mode base ≠ 0) :
    ContinuousAt (fun x => value x ^ 2 / mode x) base := by
  have eqfun : (fun x => value x ^ 2 / mode x) = fun x => value x *
      (dslope value base x / dslope mode base x) := by
    funext x
    by_cases he : x = base
    · simp [he, vzero]
    · simp only [dslope_of_ne _ he, slope_def_field, vzero, mzero, sub_zero,
        div_div_div_cancel_right₀ (sub_ne_zero.mpr he)]
      ring
  rw [eqfun]
  exact hv.continuousAt.mul ((continuousAt_dslope_same.mpr hv).div
    (continuousAt_dslope_same.mpr hm) (by simpa using simple))

theorem dirichlet_pi_wirtinger (field : ℝ → ℝ) (smooth : ContDiff ℝ 1 field)
    (leftZero : field 0 = 0) (rightZero : field π = 0) :
    0 ≤ ∫ angle in (0 : ℝ)..π, deriv field angle ^ 2 - field angle ^ 2 := by
  let boundary := fun angle => cos angle * (field angle ^ 2 / sin angle)
  let density := fun angle => deriv field angle ^ 2 - field angle ^ 2
  have hc : ContinuousOn boundary (Icc 0 π) := by
    intro angle ha
    apply ContinuousAt.continuousWithinAt
    apply continuous_cos.continuousAt.mul
    by_cases left : angle = 0
    · subst angle
      exact quotient_boundary_cont (smooth.differentiable_one 0) (differentiable_sin 0)
        leftZero sin_zero (by simp)
    by_cases right : angle = π
    · subst angle
      exact quotient_boundary_cont (smooth.differentiable_one π) (differentiable_sin π)
        rightZero sin_pi (by simp)
    exact (smooth.continuous.continuousAt.pow 2).div continuous_sin.continuousAt
      (sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne ha.1 (Ne.symm left)) (lt_of_le_of_ne ha.2 right)).ne'
  have deriv_bound (angle : ℝ) (ha : angle ∈ Ioo 0 π) : HasDerivAt boundary
      (density angle - (deriv field angle - cos angle / sin angle * field angle) ^ 2) angle := by
    have hn := (sin_pos_of_pos_of_lt_pi ha.1 ha.2).ne'
    convert! (hasDerivAt_cos angle).mul ((((smooth.differentiable_one angle).hasDerivAt).pow 2).div
      (hasDerivAt_sin angle) hn) using 1
    simp only [density, Pi.div_apply, Pi.pow_apply]
    field_simp
    ring
  have hdc : Continuous density := (smooth.continuous_deriv_one.pow 2).sub (smooth.continuous.pow 2)
  have bound := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le pi_pos.le hc
    (fun x hx => (deriv_bound x hx).hasDerivWithinAt) hdc.continuousOn.integrableOn_Icc
    (fun _ _ => sub_le_self _ (sq_nonneg _))
  simpa [boundary, density, leftZero, rightZero] using bound

theorem antiperiodic_circle_wirtinger (field : ℝ → ℝ) (smooth : ContDiff ℝ 1 field)
    (odd : ∀ angle, field (angle + π) = -field angle) :
    0 ≤ ∫ angle in (0 : ℝ)..π, deriv field angle ^ 2 - field angle ^ 2 := by
  have hpi : field π = -field 0 := by simpa using odd 0
  have zeroBetween : (0 : ℝ) ∈ uIcc (field 0) (field π) := by
    rw [hpi, mem_uIcc]
    rcases le_total (field 0) 0 with h | h
    · exact Or.inl ⟨h, by linarith⟩
    · exact Or.inr ⟨by linarith, h⟩
  obtain ⟨root, _, hroot⟩ := intermediate_value_uIcc smooth.continuous.continuousOn zeroBetween
  have rootEnd : field (π + root) = 0 := by rw [add_comm, odd, hroot, neg_zero]
  have gap := dirichlet_pi_wirtinger (fun x => field (x + root))
    (smooth.comp (contDiff_id.add contDiff_const)) (by simpa using hroot) rootEnd
  have shift (offset x : ℝ) : deriv (fun y => field (y + offset)) x = deriv field (x + offset) := by
    simpa [Function.comp_def] using ((smooth.differentiable_one (x + offset)).hasDerivAt.comp x ((hasDerivAt_id x).add_const offset)).deriv
  have derivOdd (x : ℝ) : deriv field (x + π) = -deriv field x := by
    have hf := congrArg (fun f : ℝ → ℝ => deriv f x) (funext odd)
    simpa [shift] using hf
  let density := fun x => deriv field x ^ 2 - field x ^ 2
  have periodic : Function.Periodic density π := fun x => by simp [density, derivOdd x, odd x]
  have translated : 0 ≤ ∫ x in 0..π, density (x + root) := by simpa [density, shift] using gap
  rw [intervalIntegral.integral_comp_add_right] at translated
  have he := periodic.intervalIntegral_add_eq root 0
  simpa [add_comm, density] using translated.trans_eq (by simpa [add_comm] using he)

end Cartan.Round
