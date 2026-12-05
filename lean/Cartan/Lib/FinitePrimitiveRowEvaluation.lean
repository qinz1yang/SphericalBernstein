import Cartan.Lib.TriplePrimitiveRows

noncomputable section

namespace Cartan.FinitePrimitiveRowEvaluation

open Set MeasureTheory Filter Function Topology TriplePrimitiveRows

private def integralOp (value : ℝ) : Input →L[ℝ] ℝ :=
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

private theorem integralOp_continuous : Continuous integralOp := by
  suffices LipschitzWith 1 integralOp from this.continuous
  apply LipschitzWith.of_dist_le_mul
  intro left right
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro row
  change ‖(∫ arg in (0 : ℝ)..left, row arg) - (∫ arg in (0 : ℝ)..right, row arg)‖ ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (row.continuous.intervalIntegrable (μ := volume) 0 right) (row.continuous.intervalIntegrable (μ := volume) right left),
    add_sub_cancel_left]
  simpa only [Real.norm_eq_abs, mul_comm] using intervalIntegral.norm_integral_le_of_norm_le_const
    (a := right) (b := left) (fun arg _ => row.norm_coe_le_norm arg)

def kernel : ℕ → ℝ → Input →L[ℝ] ℝ
  | 0 => integralOp
  | order + 1 => fun value => ∫ arg in (0 : ℝ)..value, kernel order arg

def valueAt : ℕ → ℝ → Input → ℝ
  | 0 => fun value row => row value
  | order + 1 => fun value row => kernel order value row

private theorem primitive_hasDeriv {Space : Type*} [NormedAddCommGroup Space] [NormedSpace ℝ Space]
    [CompleteSpace Space] {func : ℝ → Space} (cont : Continuous func) (value : ℝ) :
    HasDerivAt (fun right => ∫ arg in (0 : ℝ)..right, func arg) (func value) value :=
  intervalIntegral.integral_hasDerivAt_right (cont.intervalIntegrable ..)
    cont.stronglyMeasurable.stronglyMeasurableAtFilter cont.continuousAt

private theorem primitive_regular {Space : Type*} [NormedAddCommGroup Space] [NormedSpace ℝ Space]
    [CompleteSpace Space] {func : ℝ → Space} {order : ℕ} (smooth : ContDiff ℝ order func) :
    ContDiff ℝ (order + 1 : ℕ) (fun value => ∫ arg in (0 : ℝ)..value, func arg) := by
  rw [Nat.cast_succ, contDiff_succ_iff_deriv]
  refine ⟨fun value => (primitive_hasDeriv smooth.continuous value).differentiableAt, by simp, ?_⟩
  rwa [show deriv (fun value => ∫ arg in (0 : ℝ)..value, func arg) = func from
    funext fun value => (primitive_hasDeriv smooth.continuous value).deriv]

theorem kernel_regular (order : ℕ) : ContDiff ℝ order (kernel order) := by
  induction order with
  | zero => exact contDiff_zero.mpr integralOp_continuous
  | succ order ih => exact primitive_regular ih

theorem integral_value (order : ℕ) (value : ℝ) (row : Input) :
    valueAt (order + 1) value row = ∫ arg in (0 : ℝ)..value, valueAt order arg row := by
  cases order with
  | zero => rfl
  | succ order =>
    exact ContinuousLinearMap.intervalIntegral_apply (𝕜 := ℝ) (φ := kernel order)
      ((kernel_regular order).continuous.intervalIntegrable (μ := volume) 0 value) row

theorem evaluation_regular (order : ℕ) : ContDiff ℝ order (uncurry (valueAt order)) := by
  induction order with
  | zero =>
    have cont : Continuous (fun point : ℝ × Input => point.2 point.1) := continuous_eval.comp continuous_swap
    exact contDiff_zero.mpr cont
  | succ order ih =>
    let left := fun x row => (1 : ℝ →L[ℝ] ℝ).smulRight (valueAt order x row)
    let right := fun (x : ℝ) (_ : Input) => kernel order x
    have leftReg : ContDiff ℝ order (uncurry left) :=
      (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).contDiff.comp ih
    have rightReg : ContDiff ℝ order (uncurry right) := (kernel_regular order).comp contDiff_fst
    have total : ContDiff ℝ order (fun point : ℝ × Input => (left point.1 point.2).coprod (right point.1 point.2)) := by
      change ContDiff ℝ order (fun point : ℝ × Input => (uncurry left point).comp (.fst ℝ ℝ Input) + (uncurry right point).comp (.snd ℝ ℝ Input))
      exact (leftReg.clm_comp contDiff_const).add (rightReg.clm_comp contDiff_const)
    rw [Nat.cast_succ, contDiff_succ_iff_hasFDerivAt]
    refine ⟨_, total, fun point => (hasStrictFDerivAt_uncurry_coprod (f := valueAt (order+1))
      (f₁ := left) (f₂ := right) ?_ ?_ leftReg.continuous.continuousAt rightReg.continuous.continuousAt).hasFDerivAt⟩
    · apply Eventually.of_forall
      intro arg
      have cont := ih.continuous.comp (continuous_id.prodMk (continuous_const (y := arg.2)))
      have hd := primitive_hasDeriv cont arg.1
      rw [show (fun x => valueAt (order+1) x arg.2) = _ from funext fun x => integral_value order x arg.2]
      exact hd.hasFDerivAt
    · exact Eventually.of_forall fun arg => (kernel order arg.1).hasFDerivAt

theorem represents {order : ℕ} {func : ℝ → ℝ} (smooth : ContDiff ℝ order func)
    (zeroGerm : func =ᶠ[𝓝 0] 0) {row : Input} (rep : (row : ℝ → ℝ) = iteratedDeriv order func)
    (value : ℝ) : valueAt order value row = func value := by
  induction order generalizing func value with
  | zero => exact (congrFun rep value).trans (by simp)
  | succ order ih =>
    rw [Nat.cast_succ] at smooth
    have sd : ContDiff ℝ order (deriv func) := smooth.deriv'
    have rd : (row : ℝ → ℝ) = iteratedDeriv order (deriv func) := by simpa only [iteratedDeriv_succ'] using rep
    have zd : deriv func =ᶠ[𝓝 0] 0 := by simpa only [deriv_zero] using zeroGerm.deriv
    rw [integral_value, show (fun arg => valueAt order arg row) = deriv func from funext fun arg => ih sd zd rd arg,
      intervalIntegral.integral_deriv_eq_sub (fun arg _ => smooth.differentiable (by simp) arg)
        (sd.continuous.intervalIntegrable (μ := volume) 0 value), zeroGerm.self_of_nhds]
    simp

end Cartan.FinitePrimitiveRowEvaluation
