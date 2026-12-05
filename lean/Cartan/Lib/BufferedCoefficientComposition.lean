import Cartan.Lib.UniformInteriorDerivatives

noncomputable section

open Set Metric
open scoped ContDiff Topology

namespace Cartan.DivergenceJets.Interior

variable {Index : Type} {dim : ℕ} {site : Index → Space dim} {exponent margin : ℝ}
  {Input Output : Type} [NormedAddCommGroup Input] [NormedSpace ℝ Input]
  [NormedAddCommGroup Output] [NormedSpace ℝ Output] {tube : Index → Set Input}
  {argument : Index → Space dim → Input} {data : Index → Input → Output}

structure Coefficients (tube : Index → Set Input) (data : Index → Input → Output) : Prop where
  smooth : ∀ idx jet, jet ∈ tube idx → ContDiffAt ℝ ∞ (data idx) jet
  bounds : ∀ order : ℕ, ∃ cap : ℝ, 0 ≤ cap ∧ ∀ idx jet, jet ∈ tube idx → ‖iteratedFDeriv ℝ order (data idx) jet‖ ≤ cap

theorem Coefficients.derivative (coeff : Coefficients tube data) : Coefficients tube (fun idx => fderiv ℝ (data idx)) := by
  refine ⟨fun idx jet mem => (coeff.smooth idx jet mem).fderiv_right (by simp), fun order => ?_⟩
  obtain ⟨cap, nonneg, bound⟩ := coeff.bounds (order + 1)
  exact ⟨cap, nonneg, fun idx jet mem => norm_iteratedFDeriv_fderiv.trans_le (bound idx jet mem)⟩

theorem Coefficients.compose_base (coeff : Coefficients tube data) (positive : 0 < margin)
    (buffered : Near site (fun idx pos => ball (argument idx pos) margin ⊆ tube idx))
    (bounded : Bounded site exponent argument) : Bounded site exponent (fun idx pos => data idx (argument idx pos)) := by
  obtain ⟨rad, radPos, fits⟩ := buffered
  obtain ⟨size, sizePos, cap, capNonneg, arg⟩ := bounded
  obtain ⟨height, heightNonneg, normBound⟩ := coeff.bounds 0
  obtain ⟨slope, slopeNonneg, derivBound⟩ := coeff.bounds 1
  have dataBound (idx jet) (mem : jet ∈ tube idx) : ‖data idx jet‖ ≤ height := by simpa only [norm_iteratedFDeriv_zero] using normBound idx jet mem
  have deriv (idx jet) (mem : jet ∈ tube idx) : ‖fderiv ℝ (data idx) jet‖ ≤ slope := by simpa only [norm_iteratedFDeriv_one] using derivBound idx jet mem
  let radius := min size rad
  have safe (idx) (pos) (mem : pos ∈ ball (site idx) radius) := fits idx pos (ball_subset_ball (min_le_right ..) mem)
  have region (idx) (pos) (mem : pos ∈ ball (site idx) radius) := safe idx pos mem (mem_ball_self positive)
  have argOn := arg.shrink (show radius ≤ size from min_le_left ..)
  let rate := max slope (2 * height / margin)
  have rateNonneg : 0 ≤ rate := slopeNonneg.trans (le_max_left ..)
  refine ⟨radius, lt_min sizePos radPos, max height (rate * cap), heightNonneg.trans (le_max_left ..),
    fun idx pos mem => (coeff.smooth idx _ (region idx pos mem)).comp pos (argOn.smooth idx pos mem),
    fun idx pos mem => (dataBound idx _ (region idx pos mem)).trans (le_max_left ..), ?_⟩
  intro idx pos mem loc inside
  have lipschitz : ‖data idx (argument idx pos) - data idx (argument idx loc)‖ ≤ rate * ‖argument idx pos - argument idx loc‖ := by
    by_cases short : ‖argument idx pos - argument idx loc‖ < margin
    · have near : argument idx pos ∈ ball (argument idx loc) margin := by rwa [mem_ball, dist_eq_norm]
      have estimate := (convex_ball (argument idx loc) margin).norm_image_sub_le_of_norm_fderiv_le
        (fun jet member => (coeff.smooth idx jet (safe idx loc inside member)).differentiableAt (by simp))
        (fun jet member => deriv idx jet (safe idx loc inside member)) (mem_ball_self positive) near
      exact estimate.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _))
    · calc
        _ ≤ ‖data idx (argument idx pos)‖ + ‖data idx (argument idx loc)‖ := norm_sub_le ..
        _ ≤ 2 * height := by linarith [dataBound idx _ (region idx pos mem), dataBound idx _ (region idx loc inside)]
        _ = (2 * height / margin) * margin := (div_mul_cancel₀ _ positive.ne').symm
        _ ≤ _ := mul_le_mul (le_max_right ..) (le_of_not_gt short) positive.le rateNonneg
  calc
    _ ≤ _ := lipschitz
    _ ≤ rate * (cap * ‖pos - loc‖ ^ exponent) := mul_le_mul_of_nonneg_left (argOn.holder idx pos mem loc inside) rateNonneg
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg (norm_nonneg _) _)

theorem Coefficients.compose {order : ℕ} (coeff : Coefficients tube data) (positive : 0 < margin)
    (buffered : Near site (fun idx pos => ball (argument idx pos) margin ⊆ tube idx)) (jets : Jets site exponent order argument) :
    Jets site exponent order (fun idx pos => data idx (argument idx pos)) := by
  induction order generalizing Output with
  | zero => exact coeff.compose_base positive buffered jets.base
  | succ order previous =>
    refine ⟨coeff.compose_base positive buffered jets.1, fun index => ?_⟩
    apply ((previous coeff.derivative jets.pred).applyCLM (jets.2 index)).congr
    apply (buffered.and jets.1.smooth).mono
    intro idx pos assumptions
    exact congrArg (fun deriv : Space dim →L[ℝ] Output => deriv (axis index))
      (((coeff.smooth idx _ (assumptions.1 (mem_ball_self positive))).differentiableAt (by simp)).hasFDerivAt.comp pos
        (assumptions.2.differentiableAt (by simp)).hasFDerivAt).fderiv

end Cartan.DivergenceJets.Interior
