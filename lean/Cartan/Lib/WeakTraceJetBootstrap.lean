import Cartan.Lib.InteriorSchauderBootstrap
import Cartan.Lib.ScalarSecantSchauder
import Cartan.Lib.EllipticInteriorRegularity

noncomputable section

open Cartan.DivergenceJets Cartan.DivergenceJets.Interior
open Metric Set Filter MeasureTheory InnerProductSpace
open scoped ContDiff Topology

namespace Cartan.WeakTraceJetBootstrap

variable {Index Target : Type} [NormedAddCommGroup Target] [NormedSpace ℝ Target]
  {dim : ℕ} {site : Index → Space dim} {alpha lower : ℝ}
  {op : Index → Space dim → Space dim →L[ℝ] Space dim} {value potential load : Index → Space dim → ℝ}

theorem iterated_bounded {order : ℕ} {field : Index → Space dim → Target}
    (controlled : Jets site alpha order field) :
    Bounded site alpha (fun idx => iteratedFDeriv ℝ order (field idx)) := by
  induction order generalizing Target with
  | zero =>
    apply (controlled.base.linear (continuousMultilinearCurryFin0 ℝ (Space dim) Target).symm.toContinuousLinearEquiv.toContinuousLinearMap).congr (Near.all _)
    intro idx point
    rw [iteratedFDeriv_zero_eq_comp]; rfl
  | succ order ih =>
    have lowerJets := ih controlled.fderiv
    apply (lowerJets.linear (continuousMultilinearCurryRightEquiv' ℝ order (Space dim) Target).symm.toContinuousLinearEquiv.toContinuousLinearMap).congr (Near.all _)
    intro idx point
    exact iteratedFDeriv_succ_eq_comp_right

theorem homogeneous_first (dimension : 1 ≤ dim) (alphaPos : 0 < alpha) (alphaLt : alpha < 1)
    (lowerPos : 0 < lower) (opBound : Bounded site alpha op) (height : ℝ)
    (conditions : Near site (fun idx point => ContDiffAt ℝ ∞ (value idx) point ∧ |value idx point| ≤ height ∧
      (∀ vec, lower * ‖vec‖ ^ 2 ≤ inner ℝ (op idx point vec) vec) ∧
      fieldDivergence (fun loc => op idx loc (gradient (value idx) loc)) point = 0)) :
    Jets site alpha 1 value := by
  obtain ⟨outer, outerPos, cap, capNonneg, opOn⟩ := opBound
  obtain ⟨domain, domainPos, all⟩ := conditions
  let radius := min outer domain / 2
  have positive : 0 < radius := half_pos (lt_min outerPos domainPos)
  have fits₁ : 2 * radius ≤ outer := by dsimp [radius]; linarith [min_le_left outer domain]
  have fits₂ : 2 * radius ≤ domain := by dsimp [radius]; linarith [min_le_right outer domain]
  have hop := opOn.shrink (show radius ≤ outer by linarith)
  have facts (idx) (point) (mem : point ∈ ball (site idx) (2 * radius)) := all idx point (ball_subset_ball fits₂ mem)
  have inOuter {idx : Index} : ball (site idx) radius ⊆ ball (site idx) (2 * radius) := ball_subset_ball (by linarith)
  obtain ⟨constant, nonneg, gain⟩ := ScalarSecantSchauder.interior_gradient_estimate dimension alphaPos alphaLt
    lowerPos positive (max cap height)
  have result (idx : Index) := by
    apply gain (site idx) (op idx) (fun _ => 0) (value idx)
    · exact fun point mem => (facts idx point (inOuter mem)).2.2.1
    · exact fun point mem => (hop.bounded idx point mem).trans (le_max_left ..)
    · exact fun x hx y hy => (hop.holder idx x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_left ..)
        (Real.rpow_nonneg (norm_nonneg _) _))
    · intro x hx y hy; simp only [sub_self, norm_zero]; exact mul_nonneg (capNonneg.trans (le_max_left ..)) (Real.rpow_nonneg (norm_nonneg _) _)
    · exact fun point mem => (facts idx point (inOuter mem)).2.1.trans (le_max_right ..)
    · exact fun point mem => ((facts idx point mem).1.of_le (by simp)).contDiffWithinAt
    · exact fun point mem => (hop.smooth idx point mem).continuousAt.continuousWithinAt
    · exact continuousOn_const
    · intro test testReg compact supported
      let flux := fun point => op idx point (gradient (value idx) point)
      have reg : ContDiffOn ℝ 1 flux (ball (site idx) radius) := fun point mem =>
        (((hop.smooth idx point mem).clm_apply (gradient_smoothAt (facts idx point (inOuter mem)).1)).of_le (by simp)).contDiffWithinAt
      simp only [sub_zero]
      rw [fieldDivergence_weak isOpen_ball reg testReg compact supported,
        setIntegral_congr_fun (g := fun _ => (0 : ℝ)) measurableSet_ball
          (fun point mem => by rw [show fieldDivergence flux point = 0 from (facts idx point (inOuter mem)).2.2.2, zero_mul])]
      simp
  have derBound : Bounded site alpha (fun idx => fderiv ℝ (value idx)) := by
    refine ⟨radius / 2, half_pos positive, constant, nonneg, ?_, fun idx => (result idx).1, fun idx => (result idx).2⟩
    intro idx point mem
    exact (facts idx point (ball_subset_ball (by linarith) mem)).1.fderiv_right (by simp)
  have valBound : Bounded site alpha value := by
    apply Bounded.of_derivative_bound alphaPos alphaLt.le (nonneg.trans (le_max_right height constant))
    refine ⟨radius / 2, half_pos positive, ?_⟩
    intro idx point mem
    have data := facts idx point (ball_subset_ball (by linarith) mem)
    exact ⟨data.1, data.2.1.trans (le_max_left ..), ((result idx).1 point mem).trans (le_max_right ..)⟩
  exact ⟨valBound, fun index => derBound.linear (ContinuousLinearMap.apply ℝ ℝ (axis index))⟩

theorem scalar_source_second (dimension : 1 ≤ dim) (alphaPos : 0 < alpha) (alphaLt : alpha < 1)
    (lowerPos : 0 < lower) (opJets : Jets site alpha 1 op) (potBound : Bounded site alpha potential)
    (loadBound : Bounded site alpha load) (valJets : Jets site alpha 1 value)
    (eq : Near site (fun idx point => (∀ vec, lower * ‖vec‖ ^ 2 ≤ inner ℝ (op idx point vec) vec) ∧
      fieldDivergence (fun loc => op idx loc (gradient (value idx) loc)) point =
        potential idx point * value idx point - load idx point)) : Jets site alpha 2 value := by
  let source := fun idx point => potential idx point * value idx point - load idx point
  have sourceBound : Jets site alpha 0 source := Jets.sub (order := 0)
    (potBound.bilinear valJets.base (ContinuousLinearMap.mul ℝ ℝ)) loadBound
  refine ⟨valJets.base, fun index => ?_⟩
  let force := fun idx point => source idx point • axis index - coordinate op index idx point (gradient (value idx) point)
  have forceBound : Jets site alpha 0 force := (sourceBound.linear
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (axis index))).sub ((opJets.2 index).applyCLM valJets.gradient)
  apply linear_first_gain dimension alphaPos alphaLt lowerPos opJets.base forceBound (valJets.2 index)
  apply ((((opJets.base.smooth.and valJets.base.smooth).and sourceBound.base.smooth).and eq.germ).and eq).mono
  intro idx point assumptions
  obtain ⟨⟨⟨⟨opReg, valueReg⟩, sourceReg⟩, nearEq⟩, coercive, _⟩ := assumptions
  refine ⟨coercive, ?_⟩
  let flux := fun loc => op idx loc (gradient (value idx) loc)
  have divEq : fieldDivergence flux =ᶠ[𝓝 point] source idx := nearEq.mono fun _ h => h.2
  have fluxReg : ContDiffAt ℝ 2 flux point := (opReg.clm_apply (gradient_smoothAt valueReg)).of_le (by simp)
  have dirReg := ((fluxReg.fderiv_right (m := 1) (by decide)).clm_apply (contDiffAt_const (c := axis index))).differentiableAt one_ne_zero
  have same : residual (op idx) (force idx) (coordinate value index idx) =ᶠ[𝓝 point]
      ((fun loc => fderiv ℝ flux loc (axis index)) - (fun loc => source idx loc • axis index)) := by
    have nearOp := (opReg.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).eventually (by decide)
    have nearVal := (valueReg.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).eventually (by decide)
    filter_upwards [nearOp, nearVal] with loc aReg uReg
    have gradReg : DifferentiableAt ℝ (gradient (value idx)) loc := by
      exact ((toDual ℝ (Space dim)).symm.toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt.comp loc
        ((uReg.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero))
    have der : fderiv ℝ flux loc = _ := ((aReg.differentiableAt (by decide)).hasFDerivAt.clm_apply gradReg.hasFDerivAt).fderiv
    simp only [Interior.residual, force, Pi.sub_apply, der, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, fderiv_gradient_apply uReg]
    rw [show directionalSlope (value idx) (axis index) = coordinate value index idx from rfl]
    change _ = _ + _ - _
    abel
  rw [fieldDivergence_congr same, fieldDivergence_sub dirReg ((sourceReg.differentiableAt (by simp)).smul_const _),
    fieldDivergence_smul_axis (sourceReg.differentiableAt (by simp)), ← fderiv_fieldDivergence fluxReg,
    divEq.fderiv_eq, sub_self]

end Cartan.WeakTraceJetBootstrap
