import Cartan.Lib.PhysicalSecantJetEquation
import Cartan.Lib.SchauderCompactJetPullback

noncomputable section

open Set Metric InnerProductSpace
open MeasureTheory hiding average
open scoped ContDiff Topology

namespace Cartan.PhysicalSecantCoefficientBounds

open DivergenceJets PhysicalSecantHessianLimit PhysicalSecantDivergence PhysicalSecantJetEquation

variable {dim : ℕ} {Target : Type*} [NormedAddCommGroup Target] [NormedSpace ℝ Target]

theorem norm_average_le {field : Space dim → Target} {point direction : Space dim} {step cap : ℝ}
    (positive : 0 < step) (bounded : ∀ offset ∈ Icc 0 step, ‖field (point + offset • direction)‖ ≤ cap) :
    ‖average field direction step point‖ ≤ cap := by
  have integralBound := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := step)
    (f := fun offset => field (point + offset • direction)) (C := cap)
    (fun offset member => bounded offset (Ioc_subset_Icc_self ((uIoc_of_le positive.le) ▸ member)))
  rw [average, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr positive.le)]
  calc
    _ ≤ step⁻¹ * (cap * step) := mul_le_mul_of_nonneg_left (by simpa [abs_of_pos positive] using integralBound)
      (inv_nonneg.mpr positive.le)
    _ = cap := by field_simp

theorem norm_average_sub_le {field : Space dim → Target} {left right direction : Space dim} {step cap : ℝ}
    (positive : 0 < step)
    (leftReg : ContinuousOn (fun offset => field (left + offset • direction)) (Icc 0 step))
    (rightReg : ContinuousOn (fun offset => field (right + offset • direction)) (Icc 0 step))
    (bound : ∀ offset ∈ Icc 0 step, ‖field (left + offset • direction) - field (right + offset • direction)‖ ≤ cap) :
    ‖average field direction step left - average field direction step right‖ ≤ cap := by
  have integralBound := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := step)
    (f := fun offset => field (left + offset • direction) - field (right + offset • direction)) (C := cap)
    (fun offset member => bound offset (Ioc_subset_Icc_self ((uIoc_of_le positive.le) ▸ member)))
  rw [average, average, ← smul_sub, ← intervalIntegral.integral_sub (leftReg.intervalIntegrable_of_Icc positive.le)
    (rightReg.intervalIntegrable_of_Icc positive.le), norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr positive.le)]
  calc
    _ ≤ step⁻¹ * (cap * step) := mul_le_mul_of_nonneg_left (by simpa [abs_of_pos positive] using integralBound)
      (inv_nonneg.mpr positive.le)
    _ = cap := by field_simp

theorem difference_eq_average {field : Space dim → ℝ} {point direction : Space dim} {step : ℝ}
    (positive : 0 < step) (regular : ∀ offset ∈ Icc 0 step, ContDiffAt ℝ 1 field (point + offset • direction)) :
    difference field direction step point = average (fun site => fderiv ℝ field site direction) direction step point := by
  have lineDeriv (offset : ℝ) : HasDerivAt (fun offset : ℝ => point + offset • direction) direction offset := by
    simpa using (((hasDerivAt_id offset).smul_const direction).const_add point)
  have along : ContinuousOn (fun offset => fderiv ℝ field (point + offset • direction) direction) (Icc 0 step) :=
    fun offset member => ((((regular offset member).continuousAt_fderiv one_ne_zero).comp (f := fun s : ℝ => point + s • direction)
      (lineDeriv offset).continuousAt).clm_apply continuousAt_const).continuousWithinAt
  have identity := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := step)
    (fun offset member => ((regular offset ((uIcc_of_le positive.le) ▸ member)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
      offset (lineDeriv offset)) (along.intervalIntegrable_of_Icc positive.le)
  simpa only [difference, average, Function.comp_apply, zero_smul, add_zero] using congrArg (step⁻¹ • ·) identity.symm

theorem chord_mem {domain : Set (Jet dim)} (convex : Convex ℝ domain) {left right : Jet dim}
    (leftMem : left ∈ domain) (rightMem : right ∈ domain) {weight : ℝ} (interval : weight ∈ Icc (0 : ℝ) 1) :
    chord left right weight ∈ domain := by
  have equate : chord left right weight = (1 - weight) • left + weight • right := by unfold chord; module
  rw [equate]
  exact convex leftMem rightMem (sub_nonneg.mpr interval.2) interval.1 (sub_add_cancel ..)

theorem chord_sub_bound {left right otherLeft otherRight : Jet dim} {bound weight : ℝ}
    (first : ‖left - otherLeft‖ ≤ bound) (second : ‖right - otherRight‖ ≤ bound) (interval : weight ∈ Icc (0 : ℝ) 1) :
    ‖chord left right weight - chord otherLeft otherRight weight‖ ≤ bound := by
  have eq : chord left right weight - chord otherLeft otherRight weight =
      (1 - weight) • (left - otherLeft) + weight • (right - otherRight) := by unfold chord; module
  rw [eq]
  apply (norm_add_le ..).trans
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr interval.2), Real.norm_of_nonneg interval.1]
  nlinarith [mul_le_mul_of_nonneg_left first (sub_nonneg.mpr interval.2), mul_le_mul_of_nonneg_left second interval.1]

theorem derivative_bound {flux : Jet dim → Space dim} {domain : Set (Jet dim)} (convex : Convex ℝ domain)
    {left right : Jet dim} (leftMem : left ∈ domain) (rightMem : right ∈ domain) {cap : ℝ}
    (bounded : ∀ jet ∈ domain, ‖fderiv ℝ flux jet‖ ≤ cap) : ‖meanDerivative flux left right‖ ≤ cap := by
  have bound := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (f := fun weight => fderiv ℝ flux (chord left right weight)) (C := cap)
    (fun weight member => bounded _ (chord_mem convex leftMem rightMem (Ioc_subset_Icc_self (by simpa using member))))
  simpa [meanDerivative] using bound

theorem derivative_difference_bound {flux : Jet dim → Space dim} {domain : Set (Jet dim)} (convex : Convex ℝ domain)
    (regular : ∀ jet ∈ domain, ContDiffAt ℝ 1 flux jet) {cap : ℝ} (nonnegative : 0 ≤ cap)
    (variation : ∀ left ∈ domain, ∀ right ∈ domain, ‖fderiv ℝ flux left - fderiv ℝ flux right‖ ≤ cap * ‖left - right‖)
    {left right otherLeft otherRight : Jet dim} (hl : left ∈ domain) (hr : right ∈ domain)
    (hol : otherLeft ∈ domain) (hor : otherRight ∈ domain) {bound : ℝ}
    (first : ‖left - otherLeft‖ ≤ bound) (second : ‖right - otherRight‖ ≤ bound) :
    ‖meanDerivative flux left right - meanDerivative flux otherLeft otherRight‖ ≤ cap * bound := by
  have integrable {left right : Jet dim} (hl : left ∈ domain) (hr : right ∈ domain) :=
    meanDerivative_integrable (fun weight hm => regular _ (chord_mem convex hl hr hm))
  rw [meanDerivative, meanDerivative, ← intervalIntegral.integral_sub (integrable hl hr) (integrable hol hor)]
  have result := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (f := fun weight => fderiv ℝ flux (chord left right weight) - fderiv ℝ flux (chord otherLeft otherRight weight))
    (C := cap * bound) (by
      intro weight member
      have hm : weight ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self (by simpa using member)
      exact (variation _ (chord_mem convex hl hr hm) _ (chord_mem convex hol hor hm)).trans
        (mul_le_mul_of_nonneg_left (chord_sub_bound first second hm) nonnegative))
  simpa using result

set_option synthInstance.maxHeartbeats 400000 in
theorem mean_elliptic {flux : Jet dim → Space dim} {domain : Set (Jet dim)} (convex : Convex ℝ domain)
    (regular : ∀ jet ∈ domain, ContDiffAt ℝ 1 flux jet) {left right : Jet dim} (hl : left ∈ domain) (hr : right ∈ domain)
    {lower : ℝ} (elliptic : ∀ jet ∈ domain, ∀ vector, lower * ‖vector‖ ^ 2 ≤ inner ℝ (slopeDerivative flux jet vector) vector)
    (vector : Space dim) : lower * ‖vector‖ ^ 2 ≤ inner ℝ ((meanDerivative flux left right) (insertSlope dim vector)) vector := by
  let evaluate : (Jet dim →L[ℝ] Space dim) →L[ℝ] ℝ :=
    (innerSL ℝ vector).comp (ContinuousLinearMap.apply ℝ (Space dim) (insertSlope dim vector))
  have integrable := meanDerivative_integrable (fun weight hm => regular _ (chord_mem convex hl hr hm))
  have target : inner ℝ ((meanDerivative flux left right) (insertSlope dim vector)) vector =
      ∫ weight in (0 : ℝ)..1, evaluate (fderiv ℝ flux (chord left right weight)) := by
    rw [evaluate.intervalIntegral_comp_comm integrable, real_inner_comm]
    rfl
  rw [target]
  have continuous : ContinuousOn (fun weight => evaluate (fderiv ℝ flux (chord left right weight))) (Icc (0 : ℝ) 1) := by
    intro weight member
    exact (evaluate.continuous.continuousAt.comp (((regular _ (chord_mem convex hl hr member)).continuousAt_fderiv one_ne_zero).comp
      (continuousAt_const.add (continuousAt_id.smul continuousAt_const)))).continuousWithinAt
  have inequality := intervalIntegral.integral_mono_on (μ := volume) (a := (0 : ℝ)) (b := 1) zero_le_one
    (f := fun _ => lower * ‖vector‖ ^ 2) intervalIntegrable_const (continuous.intervalIntegrable_of_Icc zero_le_one) (by
      intro weight member
      have h := elliptic _ (chord_mem convex hl hr member) vector
      rw [slopeDerivative_apply ((regular _ (chord_mem convex hl hr member)).differentiableAt one_ne_zero), real_inner_comm] at h
      exact h)
  simpa using inequality

end Cartan.PhysicalSecantCoefficientBounds
