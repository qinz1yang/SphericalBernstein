import Cartan.Spec.cylinder_gaussian_coefficient_extension

noncomputable section

open Set Cartan.Cylinder
open scoped ContDiff

namespace Cartan.Proof

private theorem logSlopeSmooth {value : ℝ} (positive : 0 < value) :
    ContDiffAt ℝ ∞ (dslope Real.log 1) value := by
  by_cases atOne : value = 1
  · subst value
    obtain ⟨series, expansion⟩ := analyticAt_log (x := 1) zero_lt_one
    exact expansion.has_fpower_series_dslope_fslope.analyticAt.contDiffAt
  · refine (show ContDiffAt ℝ ∞ (slope Real.log 1) value from ?_).congr_of_eventuallyEq
        (dslope_eventuallyEq_slope_of_ne Real.log atOne)
    change ContDiffAt ℝ ∞ (fun arg : ℝ => slope Real.log 1 arg) value
    simp only [slope_def_field, Real.log_one, sub_zero]
    exact (Real.contDiffAt_log.mpr positive.ne').div (contDiffAt_id.sub contDiffAt_const)
      (sub_ne_zero.mpr atOne)

private def weightExtension (point : ℝ × ℝ) : ℝ :=
  point.2⁻¹ ^ 5 * Real.exp (dslope Real.log 1 (1 + point.1 / point.2 ^ 2) *
    (-(5 * point.1 + 3) / (2 * point.2 ^ 2)))

private theorem scaledWeight_eq_extension (scale radius : ℝ) (hs : 0 ≤ scale) (hr : 0 < radius) :
    scaledWeight scale radius = weightExtension (scale, radius) := by
  by_cases atZero : scale = 0
  · subst scale
    simp [scaledWeight, weightExtension, Real.deriv_log]
  · have positive : 0 < 1 + scale / radius ^ 2 := by positivity
    rw [scaledWeight, if_neg atZero, Real.rpow_def_of_pos positive, weightExtension]
    apply congrArg (fun exponent => radius⁻¹ ^ 5 * Real.exp exponent)
    have factor := sub_smul_dslope Real.log 1 (1 + scale / radius ^ 2)
    simp only [add_sub_cancel_left, smul_eq_mul, Real.log_one, sub_zero] at factor
    rw [← factor]
    dsimp only
    field_simp [atZero, hr.ne'] <;> ring

private theorem weightExtensionSmooth : ContDiffOn ℝ ∞ weightExtension (Ici 0 ×ˢ Ioi 0) := by
  intro point inside
  have hs : 0 ≤ point.1 := inside.1
  have hr : 0 < point.2 := inside.2
  have positive : 0 < 1 + point.1 / point.2 ^ 2 := by positivity
  have argSmooth : ContDiffAt ℝ ∞ (fun base : ℝ × ℝ => 1 + base.1 / base.2 ^ 2) point := by
    fun_prop (disch := positivity)
  have slopeSmooth := (logSlopeSmooth positive).fun_comp point argSmooth
  apply ContDiffAt.contDiffWithinAt
  unfold weightExtension
  refine ContDiffAt.mul ?_ (ContDiffAt.exp (slopeSmooth.mul ?_)) <;> fun_prop (disch := positivity)

theorem cylinder_gaussian_coefficient_extension : Cartan.Spec.cylinder_gaussian_coefficient_extension := by
  constructor
  · intro field member
    simp only [mem_insert_iff, mem_singleton_iff] at member
    rcases member with rfl | rfl | rfl
    · intro point inside
      have hs : 0 ≤ point.1 := inside.1
      have hr : 0 < point.2 := inside.2
      apply ContDiffAt.contDiffWithinAt
      unfold Function.uncurry shiftedTime
      fun_prop (disch := positivity)
    · intro point inside
      have hs : 0 ≤ point.1 := inside.1
      have hr : 0 < point.2 := inside.2
      apply ContDiffAt.contDiffWithinAt
      unfold Function.uncurry scaledDrift
      fun_prop (disch := positivity)
    · exact weightExtensionSmooth.congr fun point inside =>
        scaledWeight_eq_extension point.1 point.2 inside.1 inside.2
  · intro radius positive
    refine ⟨?_, ?_, ?_⟩
    · simp [shiftedTime, Real.sqrt_sq positive.le, add_self_div_two]
    · rw [scaledDrift, zero_add, Real.sqrt_sq positive.le]
      field_simp [positive.ne'] <;> ring
    · simp [scaledWeight]

end Cartan.Proof
