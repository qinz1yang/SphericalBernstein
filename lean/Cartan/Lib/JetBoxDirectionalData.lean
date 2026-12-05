import Cartan.Lib.PhysicalSlopeCharts
import Cartan.Lib.PhysicalJetDivergenceEquation

noncomputable section

open Metric Set InnerProductSpace
open scoped ContDiff Topology

namespace Cartan.JetBoxDirectionalData

open DivergenceJets PhysicalSlopeCharts

variable {dim : ℕ}

structure BallField (center : Space dim) (radius height cap forceBound : ℝ)
    (value : Space dim → ℝ) (principal : Space dim → Space dim →L[ℝ] Space dim)
    (forcing field : Space dim → Space dim) (direction : Space dim) : Prop where
  regular : ∀ pos ∈ closedBall center radius, ContDiffAt ℝ 1 value pos
  principalCont : ∀ vec, ContinuousOn (fun pos => principal pos vec) (ball center radius)
  forceCont : ContinuousOn forcing (ball center radius)
  coercive : ∀ pos ∈ ball center radius, ∀ vec, 2 * ‖vec‖ ^ 2 ≤ inner ℝ vec (principal pos vec)
  opBound : ∀ pos ∈ ball center radius, ∀ vec, ‖principal pos vec‖ ≤ cap * ‖vec‖
  forceSize : ∀ pos ∈ ball center radius, ‖forcing pos‖ ≤ forceBound
  valueSize : ∀ pos ∈ ball center radius, |value pos| ≤ height
  fieldReg : ContDiffOn ℝ 1 field (ball center radius)
  fieldAction : ∀ pos ∈ ball center radius, principal pos (gradient value pos) - forcing pos =
    fderiv ℝ field pos direction - fieldDivergence field pos • direction

theorem directional_data {heightBound slopeBound lower cap : ℝ} (positive : 0 < lower)
    {flux : Jet dim → Space dim} {source : Jet dim → ℝ} {graph : Space dim → ℝ}
    (box : BoundsOnBox heightBound slopeBound lower cap flux source)
    (reg : ContDiffOn ℝ 2 graph (ball 0 3)) (trace : TraceInBox heightBound slopeBound graph)
    (equation : ∀ pos ∈ ball (0 : Space dim) 3, divergence flux graph pos = source (firstJet graph pos))
    (direction : Space dim) (unit : ‖direction‖ ≤ 1) :
    BallField 0 2 slopeBound ((2 / lower) * cap) ((2 / lower) * (cap + cap * max 1 slopeBound))
      (directionalSlope graph direction) (fun pos => (2 / lower) • slopeDerivative flux (firstJet graph pos))
      (fun pos => (2 / lower) • linearizedForcing flux source graph direction pos)
      (flux ∘ firstJet graph) ((2 / lower) • direction) := by
  let scale := 2 / lower
  have scalePos : 0 < scale := div_pos two_pos positive
  have fit : closedBall (0 : Space dim) 2 ⊆ ball 0 3 := closedBall_subset_ball (by norm_num)
  have fits : ball (0 : Space dim) 2 ⊆ ball 0 3 := ball_subset_closedBall.trans fit
  have graphReg {pos} (member : pos ∈ ball (0 : Space dim) 3) := reg.contDiffAt (isOpen_ball.mem_nhds member)
  have jetReg {pos} (member : pos ∈ ball (0 : Space dim) 3) : ContDiffAt ℝ 1 (firstJet graph) pos :=
    contDiffAt_firstJet (graphReg member)
  have jets {pos} (member : pos ∈ ball (0 : Space dim) 3) := box pos member (graph pos)
    (trace pos member).1 (gradient graph pos) (trace pos member).2
  have fluxReg {pos} (member : pos ∈ ball (0 : Space dim) 3) : ContDiffAt ℝ 1 flux (firstJet graph pos) :=
    (jets member).1
  have opCont {pos} (member : pos ∈ ball (0 : Space dim) 3) :
      ContinuousAt (fun loc => fderiv ℝ flux (firstJet graph loc)) pos :=
    ((fluxReg member).continuousAt_fderiv one_ne_zero).comp (jetReg member).continuousAt
  have valueReg {pos} (member : pos ∈ ball (0 : Space dim) 3) : ContDiffAt ℝ 1 (directionalSlope graph direction) pos :=
    ((graphReg member).fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const
  have valueBound {pos} (member : pos ∈ ball (0 : Space dim) 3) :
      |directionalSlope graph direction pos| ≤ slopeBound := by
    calc
      _ ≤ ‖fderiv ℝ graph pos‖ * ‖direction‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖fderiv ℝ graph pos‖ := mul_le_of_le_one_right (norm_nonneg _) unit
      _ ≤ _ := (norm_fderiv_eq_norm_gradient pos).trans_le (trace pos member).2
  have composed {pos} (member : pos ∈ ball (0 : Space dim) 3) : ContDiffAt ℝ 1 (flux ∘ firstJet graph) pos :=
    (fluxReg member).comp pos (jetReg member)
  refine ⟨fun _ member => valueReg (fit member), ?_, ?_, ?_, ?_, ?_, fun _ member => valueBound (fits member),
    fun _ member => (composed (fits member)).contDiffWithinAt, ?_⟩
  · intro vec
    have cont : ContinuousOn (fun pos => fderiv ℝ flux (firstJet graph pos) ((0 : Space dim), (0 : ℝ), vec))
        (ball (0 : Space dim) 2) := fun _ member => ((opCont (fits member)).clm_apply continuousAt_const).continuousWithinAt
    exact (cont.const_smul scale).congr (fun pos member => congrArg (scale • ·)
      (slopeDerivative_apply ((fluxReg (fits member)).differentiableAt one_ne_zero) vec))
  · intro pos member
    have inside := fits member
    have sourceReg : ContDiffAt ℝ 1 source (firstJet graph pos) := (jets inside).2.1
    have srcCont := sourceReg.continuousAt.comp (jetReg inside).continuousAt
    have horizontal := (opCont inside).clm_apply ((continuousAt_const (y := direction)).prodMk
      ((valueReg inside).continuousAt.prodMk (continuousAt_const (y := (0 : Space dim)))))
    exact (((srcCont.smul (continuousAt_const (y := direction))).sub horizontal).const_smul scale).continuousWithinAt
  · intro pos member vec
    change _ ≤ inner ℝ vec (scale • slopeDerivative flux (firstJet graph pos) vec)
    rw [real_inner_smul_right]
    calc
      _ = scale * (lower * ‖vec‖ ^ 2) := by dsimp [scale]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left ((jets (fits member)).2.2.2.2 vec) scalePos.le
  · intro pos member vec
    change ‖scale • slopeDerivative flux (firstJet graph pos) vec‖ ≤ scale * cap * ‖vec‖
    rw [norm_smul, Real.norm_of_nonneg scalePos.le, mul_assoc,
      slopeDerivative_apply ((fluxReg (fits member)).differentiableAt one_ne_zero)]
    apply mul_le_mul_of_nonneg_left _ scalePos.le
    have bound := (fderiv ℝ flux (firstJet graph pos)).le_opNorm ((0 : Space dim), (0 : ℝ), vec)
    simp [Prod.norm_def] at bound
    exact bound.trans (mul_le_mul_of_nonneg_right (jets (fits member)).2.2.1 (norm_nonneg _))
  · intro pos member
    change ‖scale • linearizedForcing flux source graph direction pos‖ ≤ scale * _
    rw [norm_smul, Real.norm_of_nonneg scalePos.le]
    apply mul_le_mul_of_nonneg_left _ scalePos.le
    have bounds := jets (fits member)
    have argNorm : ‖(direction, directionalSlope graph direction pos, (0 : Space dim))‖ ≤ max 1 slopeBound := by
      simp only [Prod.norm_def, norm_zero, max_le_iff]
      exact ⟨unit.trans (le_max_left ..), (valueBound (fits member)).trans (le_max_right ..),
        zero_le_one.trans (le_max_left ..)⟩
    calc
      _ ≤ ‖source (firstJet graph pos) • direction‖ + ‖horizontalFlux flux graph direction pos‖ := norm_sub_le ..
      _ ≤ _ := by
        apply add_le_add
        · rw [norm_smul]
          exact (mul_le_of_le_one_right (norm_nonneg _) unit).trans bounds.2.2.2.1
        · exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul bounds.2.2.1 argNorm (norm_nonneg _) ((norm_nonneg _).trans bounds.2.2.1))
  · intro pos member
    have inside := fits member
    have divEq := (divergence_eq_fieldDivergence ((composed inside).differentiableAt one_ne_zero)).symm.trans
      (equation pos inside)
    rw [map_smul (fderiv ℝ (flux ∘ firstJet graph) pos)]
    simp only [smul_apply, divEq,
      fderiv_flux_firstJet (graphReg inside) ((fluxReg inside).differentiableAt one_ne_zero) direction,
      linearizedForcing, smul_sub, smul_add, smul_comm (source (firstJet graph pos)) (2 / lower)]
    abel

end Cartan.JetBoxDirectionalData
