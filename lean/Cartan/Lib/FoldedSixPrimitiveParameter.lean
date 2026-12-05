import Cartan.Lib.FoldedRowBanachParameter
import Mathlib.Analysis.Calculus.FDeriv.Partial

noncomputable section

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1200000

namespace Cartan.FoldedSixPrimitiveParameter

open Set Filter MeasureTheory Folded FoldedCenterPreparation TriplePrimitiveRows
open scoped ContDiff Topology

abbrev Parameter := FoldedRowBanachParameter.Parameter

private def integralAt (value : ℝ) : Input →L[ℝ] ℝ :=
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

private theorem integralAt_continuous : Continuous integralAt := by
  suffices LipschitzWith 1 integralAt from this.continuous
  apply LipschitzWith.of_dist_le_mul
  intro left right
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro row
  change ‖(∫ arg in (0 : ℝ)..left, row arg) - (∫ arg in (0 : ℝ)..right, row arg)‖ ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (row.continuous.intervalIntegrable (μ := volume) 0 right)
    (row.continuous.intervalIntegrable (μ := volume) right left), add_sub_cancel_left]
  simpa [Real.norm_eq_abs, mul_comm] using intervalIntegral.norm_integral_le_of_norm_le_const
    (a := right) (b := left) (fun arg _ => row.norm_coe_le_norm arg)

private def operator : ℕ → ℝ → Input →L[ℝ] ℝ
  | 0 => integralAt
  | order + 1 => fun value => ∫ arg in (0 : ℝ)..value, operator order arg

private theorem primitive_regular {Space : Type*} [NormedAddCommGroup Space] [NormedSpace ℝ Space]
    [CompleteSpace Space] {order : ℕ} {fn : ℝ → Space} (regular : ContDiff ℝ order fn) :
    ContDiff ℝ (order+1 : ℕ) (fun value => ∫ arg in (0 : ℝ)..value, fn arg) := by
  let integral := fun value => ∫ arg in (0 : ℝ)..value, fn arg
  have hd (value : ℝ) : HasDerivAt integral (fn value) value :=
    intervalIntegral.integral_hasDerivAt_right (regular.continuous.intervalIntegrable ..)
      regular.continuous.stronglyMeasurable.stronglyMeasurableAtFilter regular.continuous.continuousAt
  change ContDiff ℝ (order+1 : ℕ) integral
  rw [Nat.cast_succ, contDiff_succ_iff_deriv]
  refine ⟨fun value => (hd value).differentiableAt, by simp, ?_⟩
  rwa [show deriv integral = fn from funext fun value => (hd value).deriv]

private theorem operator_smooth (order : ℕ) : ContDiff ℝ order (operator order) := by
  induction order with
  | zero => simpa [operator] using integralAt_continuous
  | succ order previous => exact primitive_regular previous

def evaluate : ℕ → ℝ × Input → ℝ
  | 0 => fun pair => pair.2 pair.1
  | order + 1 => fun pair => operator order pair.1 pair.2

private theorem integrate (order : ℕ) (row : Input) (value : ℝ) :
    evaluate (order+1) (value,row) = ∫ arg in (0 : ℝ)..value, evaluate order (arg,row) := by
  cases order with
  | zero => rfl
  | succ order =>
    exact ContinuousLinearMap.intervalIntegral_apply (𝕜 := ℝ) (φ := operator order)
      ((operator_smooth order).continuous.intervalIntegrable (μ := volume) 0 value) row

theorem evaluate_smooth (order : ℕ) : ContDiff ℝ order (evaluate order) := by
  induction order with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_snd.eval continuous_fst
  | succ order previous =>
    let first := fun pair : ℝ × Input => (ContinuousLinearMap.id ℝ ℝ).smulRight (evaluate order pair)
    let second := fun pair : ℝ × Input => operator order pair.1
    have hf : ContDiff ℝ order first := contDiff_const.smulRight previous
    have hs : ContDiff ℝ order second := (operator_smooth order).comp contDiff_fst
    rw [Nat.cast_succ, contDiff_succ_iff_hasFDerivAt]
    refine ⟨fun pair => (first pair).coprod (second pair), ?_, ?_⟩
    · change ContDiff ℝ order (fun pair => (first pair).comp (ContinuousLinearMap.fst ℝ ℝ Input) +
        (second pair).comp (ContinuousLinearMap.snd ℝ ℝ Input))
      exact (hf.clm_comp contDiff_const).add (hs.clm_comp contDiff_const)
    · intro pair
      apply HasStrictFDerivAt.hasFDerivAt
      apply hasStrictFDerivAt_uncurry_coprod (f := fun value row => operator order value row)
        (f₁ := fun value row => first (value,row)) (f₂ := fun value row => second (value,row))
        _ _ hf.continuous.continuousAt hs.continuous.continuousAt
      · apply Eventually.of_forall
        intro pos
        have hc := previous.continuous.comp (continuous_id.prodMk (continuous_const (y := pos.2)))
        have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (μ := volume) 0 pos.1)
          hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
        have eqn := funext (integrate order pos.2)
        exact eqn.symm ▸ hd.hasFDerivAt
      · exact Eventually.of_forall fun pos => (operator order pos.1).hasFDerivAt

theorem represents {func : ℝ → ℝ} (regular : ContDiff ℝ 6 func) (zeroGerm : func =ᶠ[𝓝 0] 0)
    {row : Input} (sixth : (row : ℝ → ℝ) = iteratedDeriv 6 func) (value : ℝ) : evaluate 6 (value,row) = func value := by
  have step (order : ℕ) (bound : order < 6) (arg : ℝ) :
      (∫ site in (0 : ℝ)..arg, iteratedDeriv (order+1) func site) = iteratedDeriv order func arg := by
    have small : (order : WithTop ℕ∞) + 1 ≤ 6 := by exact_mod_cast (show order+1 ≤ 6 by omega)
    have hint := (regular.continuous_iteratedDeriv (order+1) (by simpa using small)).intervalIntegrable (μ := volume) 0 arg
    rw [iteratedDeriv_succ] at hint ⊢
    rw [intervalIntegral.integral_deriv_eq_sub (fun site _ => regular.differentiable_iteratedDeriv order (by exact_mod_cast bound) site) hint]
    simp [(zeroGerm.iteratedDeriv order).eq_of_nhds, iteratedDeriv_const_zero]
  have identity (count : ℕ) (bound : count ≤ 6) (arg : ℝ) :
      evaluate count (arg,row) = iteratedDeriv (6-count) func arg := by
    induction count generalizing arg with
    | zero => exact congrFun sixth arg
    | succ count previous =>
      rw [integrate]
      simp_rw [previous (by omega : count ≤ 6)]
      rw [show 6-count = (6-(count+1))+1 by omega]
      exact step _ (by omega) arg
  simpa using identity 6 le_rfl value

def model (original : BandRows) (change : Parameter) : BandRows :=
  fun band value => original band value + evaluate 6 (value,change band)

@[simp] theorem model_zero (original : BandRows) : model original 0 = original := by
  funext band value
  simp [model,evaluate]

theorem represents_rows {data : MovingData} {param bound : ℝ} (positive : 0 < bound) {rows : BandRows}
    (caps : SmoothCapRows (fittedRows data param) rows) (close : SixJetClose (fittedRows data param) rows bound) :
    ∃ change : Parameter, ‖change‖ ≤ bound ∧ ∀ band value, value ∈ Icc (0 : ℝ) 1 →
      model (fittedRows data param) change band value = rows band value := by
  classical
  let original := fittedRows data param
  let collar := clampedKnot 512 14 / 2
  have hc : 0 < collar := by dsimp [collar]; linarith [(ClampedKnotGeometry.caps (index := 14) le_rfl (by decide)).1]
  let err := fun band : Fin 96 => (Ioo (0 : ℝ) 1).indicator (rows band - original band)
  have interior (band) {arg : ℝ} (inside : arg ∈ Ioo (0 : ℝ) 1) : err band =ᶠ[𝓝 arg] rows band - original band := by
    filter_upwards [Ioo_mem_nhds inside.1 inside.2] with value hv using indicator_of_mem hv _
  have capZero (band) (arg : ℝ) (onCap : arg ≤ collar ∨ 1 - collar ≤ arg) : err band arg = 0 := by
    by_cases inside : arg ∈ Ioo (0 : ℝ) 1
    · rw [show err band arg = _ from indicator_of_mem inside _, Pi.sub_apply, (caps band).2 _ (Ioo_subset_Icc_self inside) onCap, sub_self]
    · exact indicator_of_notMem inside _
  have exterior (band) {arg : ℝ} (outside : arg ∉ Ioo (0 : ℝ) 1) : err band =ᶠ[𝓝 arg] 0 := by
    by_cases left : arg ≤ 0
    · filter_upwards [gt_mem_nhds (left.trans_lt hc)] with value hv using capZero band value (Or.inl hv.le)
    · have right : 1 ≤ arg := le_of_not_gt (fun ha => outside ⟨lt_of_not_ge left,ha⟩)
      filter_upwards [lt_mem_nhds (show 1-collar < arg by linarith)] with value hv using capZero band value (Or.inr hv.le)
  have regular (band) : ContDiff ℝ 6 (err band) := by
    rw [contDiff_iff_contDiffAt]; intro arg
    by_cases inside : arg ∈ Ioo (0 : ℝ) 1
    · exact (((caps band).1.of_le (by simp)).contDiffAt.sub (FoldedRowBanachParameter.fitted_regular data param band inside)).congr_of_eventuallyEq (interior band inside)
    · exact contDiffAt_const.congr_of_eventuallyEq (exterior band inside)
  have bounded (band arg) : ‖iteratedDeriv 6 (err band) arg‖ ≤ bound := by
    by_cases inside : arg ∈ Ioo (0 : ℝ) 1
    · rw [((interior band inside).iteratedDeriv 6).eq_of_nhds, iteratedDeriv_sub
        (((caps band).1.of_le (by simp)).contDiffAt) (FoldedRowBanachParameter.fitted_regular data param band inside)]
      exact (close band 6 le_rfl arg inside).le
    · rw [((exterior band inside).iteratedDeriv 6).eq_of_nhds, iteratedDeriv_const_zero]; simpa using positive.le
  let change : Parameter := fun band => BoundedContinuousFunction.ofNormedAddCommGroup
    (iteratedDeriv 6 (err band)) ((regular band).continuous_iteratedDeriv 6 le_rfl) bound (bounded band)
  refine ⟨change,(pi_norm_le_iff_of_nonneg positive.le).2 (fun band => BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ positive.le _),?_⟩
  intro band value hv
  change original band value + evaluate 6 (value,change band) = _
  rw [represents (regular band) (exterior band (arg := 0) (by simp)) rfl]
  by_cases inside : value ∈ Ioo (0 : ℝ) 1
  · rw [(interior band inside).eq_of_nhds,Pi.sub_apply]; ring
  · rw [(exterior band inside).eq_of_nhds,Pi.zero_apply,add_zero]
    apply Eq.symm ((caps band).2 _ hv ?_)
    change value ≤ collar ∨ 1 - collar ≤ value
    rcases lt_or_ge 0 value with left | left
    · right; have := not_lt.mp (fun h => inside ⟨left,h⟩); linarith
    · exact Or.inl (left.trans hc.le)

end Cartan.FoldedSixPrimitiveParameter
