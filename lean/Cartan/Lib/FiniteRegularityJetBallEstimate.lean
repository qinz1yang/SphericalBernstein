import Cartan.Lib.FiniteRegularitySlopeLift
import Cartan.Spec.bounded_jet_ball_gradient_holder

noncomputable section

open Metric Set InnerProductSpace
open scoped ContDiff Topology

namespace Cartan.FiniteRegularityJetBallEstimate

open DivergenceJets PhysicalSlopeCharts FiniteRegularitySlopeLift

theorem first_derivative_difference {dim : ℕ} (value : Vec dim → ℝ) (left right : Vec dim) :
    ‖iteratedFDeriv ℝ 1 value left - iteratedFDeriv ℝ 1 value right‖ =
      ‖fderiv ℝ value left - fderiv ℝ value right‖ := by
  let curry := continuousMultilinearCurryFin1 ℝ (Vec dim) ℝ
  have identify (point : Vec dim) : iteratedFDeriv ℝ 1 value point = curry.symm (fderiv ℝ value point) := by
    ext vectors
    exact iteratedFDeriv_one_apply (m := vectors)
  rw [identify, identify, ← map_sub, LinearIsometryEquiv.norm_map]

theorem bounded_jet_ball_gradient_holder : Spec.bounded_jet_ball_gradient_holder := by
  intro dim dimension height slope lower cap heightNonneg slopeNonneg lowerPos capNonneg
  let scale := 2 / lower
  let opBound := scale * cap
  let forcingBound := scale * (cap + cap * max 1 slope)
  have scalePos : 0 < scale := div_pos two_pos lowerPos
  have opNonneg : 0 ≤ opBound := mul_nonneg scalePos.le capNonneg
  have forceNonneg : 0 ≤ forcingBound := mul_nonneg scalePos.le
    (add_nonneg capNonneg (mul_nonneg capNonneg (zero_le_one.trans (le_max_left ..))))
  obtain ⟨exponent, constant, expPos, expLt, constNonneg, estimate⟩ :=
    holder_of_flux_derivative dimension (radius := 2) (by norm_num) slopeNonneg opNonneg forceNonneg
  let bound := max constant (max height slope)
  refine ⟨exponent, bound, expPos, expLt.le, constNonneg.trans (le_max_left ..), ?_⟩
  intro flux source graph box regular inBox equation
  let domain := ball (0 : Vec dim) 2
  have larger : closedBall (0 : Vec dim) 2 ⊆ ball 0 3 := closedBall_subset_ball (by norm_num)
  have inside : domain ⊆ ball (0 : Vec dim) 3 := ball_subset_closedBall.trans larger
  have small : ball (0 : Vec dim) 1 ⊆ ball 0 3 := ball_subset_ball (by norm_num)
  have reg (pos) (member : pos ∈ ball (0 : Vec dim) 3) := regular.contDiffAt (isOpen_ball.mem_nhds member)
  have data (pos) (member : pos ∈ ball (0 : Vec dim) 3) :
      ContDiffAt ℝ 1 flux (firstJet graph pos) ∧ ContDiffAt ℝ 1 source (firstJet graph pos) ∧
      ‖fderiv ℝ flux (firstJet graph pos)‖ ≤ cap ∧ |source (firstJet graph pos)| ≤ cap ∧
      ∀ vec, lower * ‖vec‖ ^ 2 ≤ inner ℝ vec (slopeDerivative flux (firstJet graph pos) vec) :=
    box pos member (graph pos) (inBox pos member).1 (gradient graph pos) (inBox pos member).2
  have jetReg (pos) (member : pos ∈ ball (0 : Vec dim) 3) : ContDiffAt ℝ 1 (firstJet graph) pos :=
    contDiffAt_firstJet (reg pos member)
  let potential := flux ∘ firstJet graph
  have potentialReg (pos) (member : pos ∈ domain) : ContDiffAt ℝ 1 potential pos :=
    ((data pos (inside member)).1.comp pos (jetReg pos (inside member)))
  let principal := fun pos => scale • slopeDerivative flux (firstJet graph pos)
  have derivCont : ContinuousOn (fun pos => fderiv ℝ flux (firstJet graph pos)) domain := fun pos member =>
    (((data pos (inside member)).1.continuousAt_fderiv one_ne_zero).comp
      (jetReg pos (inside member)).continuousAt).continuousWithinAt
  have principalCont (vec : Vec dim) : ContinuousOn (fun pos => principal pos vec) domain := by
    apply ((derivCont.clm_apply (continuousOn_const (c := ((0 : Vec dim), (0 : ℝ), vec)))).const_smul scale).congr
    intro pos member
    exact congrArg (scale • ·) (slopeDerivative_apply ((data pos (inside member)).1.differentiableAt one_ne_zero) vec)
  have coercive (pos) (member : pos ∈ domain) (vec : Vec dim) : 2 * ‖vec‖ ^ 2 ≤ inner ℝ vec (principal pos vec) := by
    have elliptic := (data pos (inside member)).2.2.2.2 vec
    change 2 * ‖vec‖ ^ 2 ≤ inner ℝ vec (scale • slopeDerivative flux (firstJet graph pos) vec)
    rw [real_inner_smul_right]
    calc
      _ = scale * (lower * ‖vec‖ ^ 2) := by dsimp [scale]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left elliptic scalePos.le
  have principalBound (pos) (member : pos ∈ domain) (vec : Vec dim) : ‖principal pos vec‖ ≤ opBound * ‖vec‖ := by
    have boundOp := (data pos (inside member)).2.2.1
    have estimateOp := (fderiv ℝ flux (firstJet graph pos)).le_opNorm ((0 : Vec dim), (0 : ℝ), vec)
    simp [Prod.norm_def] at estimateOp
    change ‖scale • slopeDerivative flux (firstJet graph pos) vec‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg scalePos.le, slopeDerivative_apply ((data pos (inside member)).1.differentiableAt one_ne_zero),
      show opBound * ‖vec‖ = scale * (cap * ‖vec‖) from mul_assoc ..]
    exact mul_le_mul_of_nonneg_left (estimateOp.trans (mul_le_mul_of_nonneg_right boundOp (norm_nonneg _))) scalePos.le
  refine ⟨(regular.of_le (by decide : (1 : ℕ∞ω) ≤ 2)).mono small, ?_, ?_⟩
  · intro order orderLe pos member
    interval_cases order
    · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      exact (inBox pos (small member)).1.trans ((le_max_left ..).trans (le_max_right ..))
    · rw [norm_iteratedFDeriv_one, norm_fderiv_eq_norm_gradient]
      exact (inBox pos (small member)).2.trans ((le_max_right ..).trans (le_max_right ..))
  · intro left leftMem right rightMem
    rw [first_derivative_difference]
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (mul_nonneg (constNonneg.trans (le_max_left ..))
      (Real.rpow_nonneg (norm_nonneg _) _))
    intro direction unit
    let value := directionalSlope graph direction
    let forcing := fun pos => scale • linearizedForcing flux source graph direction pos
    have valueReg (pos) (member : pos ∈ ball (0 : Vec dim) 3) : ContDiffAt ℝ 1 value pos :=
      ((reg pos member).fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const
    have directionBound (pos) (member : pos ∈ ball (0 : Vec dim) 3) : |value pos| ≤ slope := by
      have estimateSlope := (fderiv ℝ graph pos).le_opNorm direction
      rw [unit, mul_one, norm_fderiv_eq_norm_gradient] at estimateSlope
      exact estimateSlope.trans (inBox pos member).2
    have forceCont : ContinuousOn forcing domain := by
      have sourceCont : ContinuousOn (source ∘ firstJet graph) domain := fun pos member =>
        (((data pos (inside member)).2.1.continuousAt).comp (jetReg pos (inside member)).continuousAt).continuousWithinAt
      have valueCont : ContinuousOn value domain := fun pos member => (valueReg pos (inside member)).continuousAt.continuousWithinAt
      exact ((sourceCont.smul (continuousOn_const (c := direction))).sub
        (derivCont.clm_apply (continuousOn_const.prodMk (valueCont.prodMk continuousOn_const)))).const_smul scale
    have forceBound (pos) (member : pos ∈ domain) : ‖forcing pos‖ ≤ forcingBound := by
      have limits := data pos (inside member)
      have argBound : ‖(direction, value pos, (0 : Vec dim))‖ ≤ max 1 slope := by
        simp only [Prod.norm_def, norm_zero, max_le_iff]
        exact ⟨unit.le.trans (le_max_left ..), (directionBound pos (inside member)).trans (le_max_right ..),
          zero_le_one.trans (le_max_left ..)⟩
      change ‖scale • (_ - _)‖ ≤ scale * _
      rw [norm_smul, Real.norm_of_nonneg scalePos.le]
      apply mul_le_mul_of_nonneg_left _ scalePos.le
      apply (norm_sub_le ..).trans
      apply add_le_add
      · simpa [norm_smul, unit, Real.norm_eq_abs] using limits.2.2.2.1
      · exact ((fderiv ℝ flux (firstJet graph pos)).le_opNorm _).trans
          (mul_le_mul limits.2.2.1 argBound (norm_nonneg _) capNonneg)
    have fluxLaw (pos) (member : pos ∈ domain) : principal pos (gradient value pos) - forcing pos =
        scale • (fderiv ℝ potential pos direction - fieldDivergence potential pos • direction) := by
      have divEq := divergence_eq_fieldDivergence (flux := flux) (graph := graph)
        ((potentialReg pos member).differentiableAt one_ne_zero)
      change scale • slopeDerivative flux (firstJet graph pos) (gradient (directionalSlope graph direction) pos) -
        scale • linearizedForcing flux source graph direction pos = scale •
        (fderiv ℝ (flux ∘ firstJet graph) pos direction - fieldDivergence (flux ∘ firstJet graph) pos • direction)
      rw [← divEq, equation pos (inside member),
        fderiv_flux_firstJet (reg pos (inside member)) ((data pos (inside member)).1.differentiableAt one_ne_zero), ← smul_sub]
      unfold linearizedForcing
      congr 1
      abel
    have pair := estimate 0 principal forcing potential value direction scale
      (fun pos member => valueReg pos (larger member)) (fun pos member => (potentialReg pos member).contDiffWithinAt)
      principalCont forceCont coercive principalBound forceBound (fun pos member => directionBound pos (inside member))
      fluxLaw left (by simpa using leftMem) right (by simpa using rightMem)
    exact pair.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg (norm_nonneg _) _))

end Cartan.FiniteRegularityJetBallEstimate
