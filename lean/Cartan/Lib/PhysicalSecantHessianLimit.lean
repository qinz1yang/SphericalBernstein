import Cartan.Lib.ScalarSecantSchauder
import Cartan.Lib.EllipticInteriorRegularity

noncomputable section

open Set Filter Metric
open scoped Topology ContDiff

namespace Cartan.PhysicalSecantHessianLimit

open DivergenceJets EllipticRegularity

variable {dim : ℕ}

def difference {Target : Type*} [AddCommGroup Target] [Module ℝ Target]
    (field : Space dim → Target) (direction : Space dim) (step : ℝ) (point : Space dim) : Target :=
  step⁻¹ • (field (point + step • direction) - field point)

theorem fderiv_difference {Target : Type*} [NormedAddCommGroup Target] [NormedSpace ℝ Target]
    {field : Space dim → Target} {direction point : Space dim} {step : ℝ}
    (here : DifferentiableAt ℝ field point) (there : DifferentiableAt ℝ field (point + step • direction)) :
    fderiv ℝ (difference field direction step) point = difference (fderiv ℝ field) direction step point := by
  have translated := there.hasFDerivAt.comp point ((hasFDerivAt_id point (𝕜 := ℝ)).add_const (step • direction))
  change fderiv ℝ (step⁻¹ • ((field ∘ fun pos => id pos + step • direction) - field)) point = _
  simpa only [difference, ContinuousLinearMap.comp_id] using ((translated.sub here.hasFDerivAt).const_smul step⁻¹).fderiv

theorem gradient_difference {field : Space dim → ℝ} {direction point : Space dim} {step : ℝ}
    (here : DifferentiableAt ℝ field point) (there : DifferentiableAt ℝ field (point + step • direction)) :
    gradient (difference field direction step) point = difference (gradient field) direction step point := by
  change (InnerProductSpace.toDual ℝ (Space dim)).symm (fderiv ℝ (difference field direction step) point) = _
  rw [fderiv_difference here there]
  simp only [difference, map_smul, map_sub, gradient]

theorem derivative_difference_limit {field : Space dim → ℝ} {point : Space dim}
    (regular : ContDiffAt ℝ 2 field point) (direction : Space dim) :
    Tendsto (fun step : ℝ => fderiv ℝ (difference field direction step) point) (𝓝[>] 0)
      (𝓝 (fderiv ℝ (fderiv ℝ field) point direction)) := by
  have first := (regular.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have limit := first.hasFDerivAt.hasLineDerivAt direction |>.tendsto_slope_zero_right
  apply limit.congr'
  have near : ∀ᶠ step : ℝ in 𝓝[>] 0, ContDiffAt ℝ 2 field (point + step • direction) := by
    have translated : ContinuousAt (fun step : ℝ => point + step • direction) 0 := by fun_prop
    apply eventually_nhdsWithin_of_eventually_nhds
    exact (by simpa using translated.tendsto : Tendsto (fun step : ℝ => point + step • direction) (𝓝 0) (𝓝 point)).eventually
      (regular.eventually (by simp))
  filter_upwards [near] with step smooth
  exact (fderiv_difference (regular.differentiableAt (by decide)) (smooth.differentiableAt (by decide))).symm

private def curryHessian (dim : ℕ) := (continuousMultilinearCurryRightEquiv' ℝ 1 (Space dim) ℝ).trans
  (continuousMultilinearCurryFin1 ℝ (Space dim) (Space dim →L[ℝ] ℝ))

private theorem curry_hessian_eq (field : Space dim → ℝ) (point : Space dim) :
    curryHessian dim (iteratedFDeriv ℝ 2 field point) = fderiv ℝ (fderiv ℝ field) point := by
  ext direction vector
  simp [curryHessian, iteratedFDeriv_two_apply]

theorem second_jets_of_secants {field : Space dim → ℝ} {domain : Set (Space dim)} (opened : IsOpen domain)
    (regular : ContDiffOn ℝ 2 field domain) {exponent bound : ℝ} (nonnegative : 0 ≤ bound)
    (value : ∀ point ∈ domain, |field point| ≤ bound) (first : ∀ point ∈ domain, ‖fderiv ℝ field point‖ ≤ bound)
    (secants : ∀ direction : Space dim, ‖direction‖ = 1 → ∀ᶠ step : ℝ in 𝓝[>] 0,
      (∀ point ∈ domain, ‖fderiv ℝ (difference field direction step) point‖ ≤ bound) ∧
      ∀ left ∈ domain, ∀ right ∈ domain,
        ‖fderiv ℝ (difference field direction step) left - fderiv ℝ (difference field direction step) right‖ ≤
          bound * ‖left - right‖ ^ exponent) : HolderJetBound domain 2 exponent bound field := by
  have limit (point) (member : point ∈ domain) := derivative_difference_limit (regular.contDiffAt (opened.mem_nhds member))
  refine ⟨regular, ?_, ?_⟩
  · intro order leTwo point member
    interval_cases order
    · simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using value point member
    · simpa only [norm_iteratedFDeriv_one] using first point member
    · rw [← (curryHessian dim).norm_map, curry_hessian_eq]
      apply ContinuousLinearMap.opNorm_le_of_unit_norm nonnegative
      intro direction unit
      exact le_of_tendsto ((limit point member direction).norm) ((secants direction unit).mono fun _ h => h.1 point member)
  · intro left hl right hr
    rw [← (curryHessian dim).norm_map, map_sub, curry_hessian_eq, curry_hessian_eq]
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (mul_nonneg nonnegative (Real.rpow_nonneg (norm_nonneg _) _))
    intro direction unit
    exact le_of_tendsto (((limit left hl direction).sub (limit right hr direction)).norm)
      ((secants direction unit).mono fun _ h => h.2 left hl right hr)

end Cartan.PhysicalSecantHessianLimit
