import Mathlib

noncomputable section

namespace Cartan.TriplePrimitiveRows

open MeasureTheory Set Filter
open scoped Topology BoundedContinuousFunction ContDiff

abbrev Input := BoundedContinuousFunction ℝ ℝ

private def first (value : ℝ) : Input →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun row => ∫ arg in (0 : ℝ)..value, row arg
      map_add' := fun left right => intervalIntegral.integral_add
        (left.continuous.intervalIntegrable ..) (right.continuous.intervalIntegrable ..)
      map_smul' := fun scalar row => by
        change (∫ arg in (0 : ℝ)..value, scalar • row arg) = scalar • _
        rw [intervalIntegral.integral_smul] }
    |value| (fun row => by
      simpa [mul_comm] using intervalIntegral.norm_integral_le_of_norm_le_const
        (a := 0) (b := value) (fun arg _ => row.norm_coe_le_norm arg))

private theorem continuous_first : Continuous first := by
  suffices LipschitzWith 1 first from this.continuous
  apply LipschitzWith.of_dist_le_mul
  intro left right
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro row
  change ‖(∫ arg in (0 : ℝ)..left, row arg) - (∫ arg in (0 : ℝ)..right, row arg)‖ ≤ _
  have add := intervalIntegral.integral_add_adjacent_intervals
    (row.continuous.intervalIntegrable (μ := volume) 0 right)
    (row.continuous.intervalIntegrable (μ := volume) right left)
  rw [← add, add_sub_cancel_left]
  simpa only [Real.norm_eq_abs, mul_comm] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := right) (b := left)
      (fun arg _ => row.norm_coe_le_norm arg)

private def primitive {space : Type*} [NormedAddCommGroup space] [NormedSpace ℝ space]
    (func : ℝ → space) (value : ℝ) := ∫ arg in (0 : ℝ)..value, func arg

private theorem primitive_regular {space : Type*} [NormedAddCommGroup space] [NormedSpace ℝ space]
    [CompleteSpace space] {order : ℕ} {func : ℝ → space} (regular : ContDiff ℝ order func) :
    ContDiff ℝ (order + 1 : ℕ) (primitive func) := by
  have hd (arg : ℝ) : HasDerivAt (primitive func) (func arg) arg :=
    intervalIntegral.integral_hasDerivAt_right (regular.continuous.intervalIntegrable ..)
      regular.continuous.stronglyMeasurable.stronglyMeasurableAtFilter regular.continuous.continuousAt
  rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
  refine ⟨fun arg => (hd arg).differentiableAt, by simp, ?_⟩
  rwa [show deriv (primitive func) = func from funext fun arg => (hd arg).deriv]

def kernel := primitive (primitive first)

theorem kernel_regular : ContDiff ℝ 2 kernel :=
  primitive_regular (order := 1) (primitive_regular (order := 0) (by simpa using continuous_first))

theorem represents {func : ℝ → ℝ} (regular : ContDiff ℝ 3 func)
    (zeroGerm : func =ᶠ[𝓝 0] 0) {row : Input} (third : (row : ℝ → ℝ) = iteratedDeriv 3 func) :
    ∀ value, kernel value row = func value := by
  have step (order : ℕ) (ho : order < 3) (value : ℝ) :
      (∫ arg in (0 : ℝ)..value, iteratedDeriv (order + 1) func arg) = iteratedDeriv order func value := by
    have hn : (order : WithTop ℕ∞) + 1 ≤ 3 := by exact_mod_cast (show order + 1 ≤ 3 by omega)
    have hz := (zeroGerm.iteratedDeriv order).eq_of_nhds
    have hint := (regular.continuous_iteratedDeriv (order+1) (by simpa using hn)).intervalIntegrable (μ := volume) 0 value
    rw [iteratedDeriv_succ] at hint ⊢
    rw [intervalIntegral.integral_deriv_eq_sub (fun arg _ => regular.differentiable_iteratedDeriv order (by exact_mod_cast ho) arg) hint]
    simp [hz, iteratedDeriv_const_zero]
  have evalInt {func : ℝ → Input →L[ℝ] ℝ} (hc : Continuous func) (value : ℝ) :
      primitive func value row = ∫ arg in (0 : ℝ)..value, func arg row := by
    exact ContinuousLinearMap.intervalIntegral_apply (𝕜 := ℝ) (φ := func) (hc.intervalIntegrable (μ := volume) 0 value) row
  have hfirst (value : ℝ) : first value row = iteratedDeriv 2 func value := by
    change (∫ arg in (0 : ℝ)..value, row arg) = _
    simp_rw [show ∀ arg, row arg = iteratedDeriv 3 func arg from congrFun third]
    exact step 2 (by decide) value
  have hsecond (value : ℝ) : primitive first value row = iteratedDeriv 1 func value := by
    rw [evalInt continuous_first]; simp_rw [hfirst]; exact step 1 (by decide) value
  intro value
  unfold kernel
  rw [evalInt (primitive_regular (order := 0) (by simpa using continuous_first)).continuous]
  simp_rw [hsecond]
  simpa using step 0 (by decide) value

end Cartan.TriplePrimitiveRows
