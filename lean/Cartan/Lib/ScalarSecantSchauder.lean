import Cartan.Lib.ScalarSchauderForms

noncomputable section

open Metric Set MeasureTheory InnerProductSpace
open scoped ContDiff Topology

namespace Cartan.ScalarSecantSchauder

open DivergenceJets DifferentialGeometry.Analysis.Schauder

variable {dim : ℕ}

private theorem form_bound (operator : Space dim →L[ℝ] Space dim) (left right : LineJet dim) :
    |principalPair operator left right| ≤ ‖operator‖ * ‖left‖ * ‖right‖ := by
  change |inner ℝ (operator (lineGradient left)) (lineGradient right)| ≤ _
  simpa only [norm_lineGradient] using (abs_real_inner_le_norm ..).trans
    (mul_le_mul_of_nonneg_right (operator.le_opNorm (lineGradient left)) (norm_nonneg (lineGradient right)))

theorem interior_gradient_estimate (dimension : 1 ≤ dim) {exponent lower radius : ℝ}
    (positive : 0 < exponent) (small : exponent < 1) (elliptic : 0 < lower) (size : 0 < radius) (cap : ℝ) :
    ∃ bound : ℝ, 0 ≤ bound ∧ ∀ (center : Space dim) (principal : Space dim → Space dim →L[ℝ] Space dim)
      (forcing : Space dim → Space dim) (value : Space dim → ℝ),
      let domain := ball center radius
      (∀ point ∈ domain, ∀ vector, lower * ‖vector‖ ^ 2 ≤ inner ℝ (principal point vector) vector) →
      (∀ point ∈ domain, ‖principal point‖ ≤ cap) →
      (∀ left ∈ domain, ∀ right ∈ domain,
        ‖principal left - principal right‖ ≤ cap * ‖left - right‖ ^ exponent) →
      (∀ left ∈ domain, ∀ right ∈ domain,
        ‖forcing left - forcing right‖ ≤ cap * ‖left - right‖ ^ exponent) →
      (∀ point ∈ domain, |value point| ≤ cap) →
      ContDiffOn ℝ 2 value (ball center (2 * radius)) →
      ContinuousOn principal domain → ContinuousOn forcing domain →
      (∀ test : Space dim → ℝ, ContDiff ℝ 1 test → HasCompactSupport test → tsupport test ⊆ domain →
        (∫ point in domain, fderiv ℝ test point (principal point (gradient value point) - forcing point)) = 0) →
      (∀ point ∈ ball center (radius / 2), ‖fderiv ℝ value point‖ ≤ bound) ∧
      ∀ left ∈ ball center (radius / 2), ∀ right ∈ ball center (radius / 2),
        ‖fderiv ℝ value left - fderiv ℝ value right‖ ≤ bound * ‖left - right‖ ^ exponent := by
  obtain ⟨constant, estimate⟩ := legendre_system_interior_c1alpha_estimate dim 1 dimension exponent positive small
    lower cap radius elliptic size
  refine ⟨|constant|, abs_nonneg _, ?_⟩
  intro center principal forcing value domain coercive operatorBound operatorHolder forceHolder valueBound regular
    principalCont forcingCont weak
  have larger : radius < 2 * radius := by linarith
  have inside : domain ⊆ ball center (2 * radius) := ball_subset_ball larger.le
  let encode := scalarLine.toContinuousLinearEquiv.toContinuousLinearMap
  let encoded := scalarLine ∘ value
  have encReg : ContDiffOn ℝ 2 encoded (ball center (2 * radius)) :=
    scalarLine.toContinuousLinearEquiv.contDiff.comp_contDiffOn regular
  have derReg : ContDiffOn ℝ 1 (fderiv ℝ encoded) (ball center (2 * radius)) := fun point member =>
    ((encReg.contDiffAt (isOpen_ball.mem_nhds member)).fderiv_right (by decide)).contDiffWithinAt
  obtain ⟨ownBound, own⟩ := isLocallyHolderCk_of_contDiffOn_succ (Space dim) (LineJet dim) 0 exponent
    (fderiv ℝ encoded) _ positive small.le isOpen_ball derReg (closedBall center radius) (isCompact_closedBall ..)
    (closedBall_subset_ball larger)
  have differentiable (point) (member : point ∈ domain) : DifferentiableAt ℝ value point :=
    (regular.contDiffAt (isOpen_ball.mem_nhds (inside member))).differentiableAt (by decide)
  have gradientCont : ContinuousOn (gradient value) domain := fun point member =>
    ((toDual ℝ (Space dim)).symm.continuousAt.comp ((regular.contDiffAt
      (isOpen_ball.mem_nhds (inside member))).continuousAt_fderiv (by decide))).continuousWithinAt
  have result := estimate center (fun point => principalPair (principal point))
    (fun point => forcingPair (forcing point)) encoded
    (fun point member form => (norm_lineGradient form) ▸ coercive point member (lineGradient form))
    (fun point member first second => (form_bound _ first second).trans (by gcongr; exact operatorBound point member))
    (fun left hl right hr first second => by
      change |inner ℝ (principal left (lineGradient first)) (lineGradient second) -
        inner ℝ (principal right (lineGradient first)) (lineGradient second)| ≤ _
      rw [← inner_sub_left]
      exact (form_bound (principal left - principal right) first second).trans (by gcongr; exact operatorHolder left hl right hr))
    (fun left hl right hr form => by
      change |inner ℝ (forcing left) (lineGradient form) - inner ℝ (forcing right) (lineGradient form)| ≤ _
      rw [← inner_sub_left]
      exact (abs_real_inner_le_norm ..).trans (by rw [norm_lineGradient]; gcongr; exact forceHolder left hl right hr))
    (fun point member => (scalarLine.norm_map _).trans_le (valueBound point member))
    ((encReg.of_le (by decide)).mono inside)
    ⟨ownBound, fun left hl right hr => by
      simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map] using
        own left (ball_subset_closedBall hl) right (ball_subset_closedBall hr)⟩
    (scalar_system_weak differentiable (principalCont.clm_apply gradientCont) forcingCont weak isOpen_ball)
  have derivEq (point) (member : point ∈ domain) : fderiv ℝ encoded point = encode.comp (fderiv ℝ value point) :=
    (encode.hasFDerivAt.comp point (differentiable point member).hasFDerivAt).fderiv
  have normEq (field : Space dim →L[ℝ] ℝ) : ‖encode.comp field‖ = ‖field‖ := by
    apply le_antisymm
    · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro vector
      simpa only [ContinuousLinearMap.comp_apply, show ∀ scalar, ‖encode scalar‖ = ‖scalar‖ from scalarLine.norm_map] using
        field.le_opNorm vector
    · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro vector
      simpa only [ContinuousLinearMap.comp_apply, show ∀ scalar, ‖encode scalar‖ = ‖scalar‖ from scalarLine.norm_map] using
        (encode.comp field).le_opNorm vector
  have half : ball center (radius / 2) ⊆ domain := ball_subset_ball (half_le_self size.le)
  constructor
  · intro point member
    exact ((normEq _).symm.trans_le ((derivEq point (half member)) ▸ result.1 point member)).trans (le_abs_self constant)
  · intro left hl right hr
    have bound := (result.2 left hl right hr).trans
      (mul_le_mul_of_nonneg_right (le_abs_self constant) (Real.rpow_nonneg (norm_nonneg _) _))
    rwa [derivEq left (half hl), derivEq right (half hr), ← ContinuousLinearMap.comp_sub, normEq] at bound

end Cartan.ScalarSecantSchauder
